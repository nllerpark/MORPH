"""Command-line interface for MORPH.

Commands:
    morph parse <file> [--frontend tex|python|discourse] [--json]
    morph lower <proof> [--statement <stmt>] [--json]
    morph compile <proof> [--statement <stmt>] [--out <out.lean>] [--json]
    morph verify <proof> [--statement <stmt>] [--out <out.lean>] [--json]
    morph explain <diagnostics.json>
    morph protocol <request.json>
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .diagnostics import ProofStatus
from .exposition.synchronization import audit_exposition_file
from .ir import print_ir
from .passes.lowering import lower_ast_to_ir
from .pipeline import MorphCompiler
from .protocol import (
    build_local_repair_requests,
    format_human_explanation,
    process_submission,
)
from .reverse.lean_environment import AmbiguousDeclarationError
from .reverse.reverse_pipeline import MorphReverseCompiler


def _repo_root() -> Path:
    # Prefer repository root containing lakefile.lean
    here = Path.cwd().resolve()
    if (here / "lakefile.lean").exists():
        return here
    pkg_root = Path(__file__).resolve().parents[2]
    if (pkg_root / "lakefile.lean").exists():
        return pkg_root
    return here


def cmd_parse(args: argparse.Namespace) -> int:
    compiler = MorphCompiler(_repo_root())
    src_path = Path(args.file)
    source = src_path.read_text(encoding="utf-8")
    frontend = compiler.detect_frontend(str(src_path), args.frontend)
    ast_thm, diags = compiler.parse_statement(source, frontend=frontend, filename=str(src_path))
    payload = {
        "status": ProofStatus.PARSED.value if ast_thm else ProofStatus.OPEN.value,
        "frontend": frontend,
        "ast": ast_thm.to_dict() if ast_thm else None,
        "diagnostics": [d.to_dict() for d in diags],
    }
    if args.json:
        print(json.dumps(payload, indent=2))
    else:
        if ast_thm:
            ir = lower_ast_to_ir(ast_thm)
            print(f"Parsed `{ast_thm.name}` ({frontend})")
            print(print_ir(ir))
        else:
            print(format_human_explanation(payload))
    return 0 if ast_thm else 1


def cmd_lower(args: argparse.Namespace) -> int:
    compiler = MorphCompiler(_repo_root())
    proof_path = Path(args.proof)
    proof_src = proof_path.read_text(encoding="utf-8")
    proof_fe = compiler.detect_frontend(str(proof_path), args.frontend)

    stmt_src = None
    stmt_fe = "tex"
    stmt_file = "<statement>"
    if args.statement:
        stmt_path = Path(args.statement)
        stmt_src = stmt_path.read_text(encoding="utf-8")
        stmt_fe = compiler.detect_frontend(str(stmt_path), args.statement_frontend)
        stmt_file = str(stmt_path)

    res = compiler.compile_and_verify(
        proof_source=proof_src,
        proof_frontend=proof_fe,
        proof_filename=str(proof_path),
        statement_source=stmt_src,
        statement_frontend=stmt_fe,
        statement_filename=stmt_file,
        verify=False,
    )
    if args.json:
        print(json.dumps(res.to_dict(), indent=2))
    else:
        print(res.ir_text)
        if res.diagnostics:
            print("\n" + format_human_explanation(res.to_dict()))
    return 0 if res.ir is not None and res.status != ProofStatus.OPEN else 1


def cmd_compile_or_verify(args: argparse.Namespace, verify: bool) -> int:
    compiler = MorphCompiler(_repo_root(), profile=getattr(args, "profile", None))
    proof_path = Path(args.proof)
    proof_src = proof_path.read_text(encoding="utf-8")
    proof_fe = compiler.detect_frontend(str(proof_path), args.frontend)

    stmt_src = None
    stmt_fe = "tex"
    stmt_file = "<statement>"
    if args.statement:
        stmt_path = Path(args.statement)
        stmt_src = stmt_path.read_text(encoding="utf-8")
        stmt_fe = compiler.detect_frontend(str(stmt_path), args.statement_frontend)
        stmt_file = str(stmt_path)

    out_path = Path(args.out) if args.out else None
    res = compiler.compile_and_verify(
        proof_source=proof_src,
        proof_frontend=proof_fe,
        proof_filename=str(proof_path),
        statement_source=stmt_src,
        statement_frontend=stmt_fe,
        statement_filename=stmt_file,
        verify=verify,
        out_lean_path=out_path,
    )
    data = res.to_dict()
    data["local_repair_requests"] = [r.to_dict() for r in build_local_repair_requests(res)]

    if args.diagnostics_out:
        Path(args.diagnostics_out).write_text(json.dumps(data, indent=2), encoding="utf-8")

    if args.json:
        print(json.dumps(data, indent=2))
    else:
        if not verify:
            if res.lean_code:
                if out_path:
                    print(f"Wrote generated Lean 4 to {out_path} (status: {res.status.value})")
                else:
                    print(res.lean_code)
            else:
                print(format_human_explanation(data))
        else:
            print(f"Theorem: {res.theorem_name}")
            print(f"Status:  {res.status.value}")
            print(f"Profile: {res.profile}")
            if res.statement_check:
                print(f"Statement preserved: {res.statement_check.preserved}")
            if res.axiom_audit:
                print(
                    f"Axiom audit clean:   {res.axiom_audit.clean} "
                    f"(axioms: {res.axiom_audit.axioms})"
                )
            if res.repairs_applied:
                print(f"Local repairs:       {len(res.repairs_applied)}")
            if res.diagnostics:
                print("\n" + format_human_explanation(data))

    if verify:
        return 0 if res.status == ProofStatus.PROVED else 1
    return 0 if res.lean_code and res.status != ProofStatus.OPEN else 1


def cmd_explain(args: argparse.Namespace) -> int:
    data = json.loads(Path(args.diagnostics_json).read_text(encoding="utf-8"))
    print(format_human_explanation(data))
    return 0


def cmd_protocol(args: argparse.Namespace) -> int:
    req_data = json.loads(Path(args.request_json).read_text(encoding="utf-8"))
    resp = process_submission(req_data, repo_root=_repo_root())
    print(json.dumps(resp, indent=2))
    return 0 if resp.get("status") == ProofStatus.PROVED.value else 1


def cmd_decompile(args: argparse.Namespace) -> int:
    rev = MorphReverseCompiler(_repo_root(), profile=args.profile)
    thms = [t.strip() for t in args.theorem.split(",") if t.strip()] if args.theorem else None
    try:
        if args.file:
            results = rev.decompile_lean_file(
                Path(args.file),
                theorem_names=thms,
                level=args.level,
                roundtrip=False,
            )
        elif args.module and thms:
            results = rev.decompile_module_theorems(
                args.module,
                thms,
                level=args.level,
                roundtrip=False,
            )
        else:
            print("Error: specify either a .lean file or `--module <Mod> --theorem <name>`.", file=sys.stderr)
            return 2
    except AmbiguousDeclarationError as exc:
        print(f"Error: {exc}", file=sys.stderr)
        return 2

    if args.format == "json" or args.json:
        out_str = json.dumps([r.to_dict() for r in results], indent=2)
    elif args.format == "markdown":
        out_str = "\n\n---\n\n".join(r.markdown_output for r in results)
    else:
        out_str = "\n\n".join(r.tex_output for r in results)

    if args.out:
        out_p = Path(args.out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(out_str, encoding="utf-8")
        print(f"Wrote {args.format} exposition ({len(results)} declaration(s)) -> {out_p}")
    else:
        print(out_str)
    return 0 if all(r.extracted.ok for r in results) else 1


def cmd_document(args: argparse.Namespace) -> int:
    rev = MorphReverseCompiler(_repo_root(), profile=args.profile)
    thms = [t.strip() for t in args.theorems.split(",") if t.strip()] if args.theorems else None
    doc = rev.generate_project_document(
        lean_file=Path(args.file) if args.file else None,
        module=args.module,
        theorem_names=thms,
        root_theorem=args.root_theorem,
        title=args.title,
    )
    if args.format == "json":
        out_str = json.dumps(doc.to_dict(), indent=2)
    elif args.format == "markdown":
        out_str = doc.markdown_document
    else:
        out_str = doc.tex_document

    if args.out:
        out_p = Path(args.out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(out_str, encoding="utf-8")
        print(f"Wrote Level 6 project document -> {out_p}")
    else:
        print(out_str)
    return 0


def cmd_roundtrip(args: argparse.Namespace) -> int:
    rev = MorphReverseCompiler(_repo_root(), profile=args.profile)
    thms = [args.theorem] if args.theorem else None
    results = rev.decompile_lean_file(Path(args.file), theorem_names=thms, level="exposition", roundtrip=True)
    if args.json:
        print(json.dumps([r.to_dict() for r in results], indent=2))
    else:
        for r in results:
            print(
                f"{r.extracted.name}: status={r.trust.highest_status().value} "
                f"roundtrip={r.roundtrip_status} debruijn={r.debruijn_hash[:12]}"
            )
    return 0 if all(r.trust.round_trip_verified for r in results) else 1


def cmd_audit_exposition(args: argparse.Namespace) -> int:
    rep = audit_exposition_file(Path(args.doc_file))
    print(json.dumps(rep, indent=2))
    return 0 if rep["valid_manifest"] else 1


def cmd_sync(args: argparse.Namespace) -> int:
    rev = MorphReverseCompiler(_repo_root(), profile=args.profile)
    rep = rev.sync_document(Path(args.doc_file), lean_file=Path(args.file) if args.file else None)
    print(json.dumps(rep.to_dict(), indent=2))
    return 0 if not rep.stale else 1


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="morph",
        description="MORPH Multi-Frontend Mathematical Proof Compiler",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_parse = sub.add_parser("parse", help="Parse a TeX, Python, or Discourse mathematical source")
    p_parse.add_argument("file", help="Input file path")
    p_parse.add_argument("--frontend", choices=["tex", "python", "discourse"], default=None)
    p_parse.add_argument("--json", action="store_true")

    p_lower = sub.add_parser("lower", help="Lower proof source to normalized Typed Proof IR")
    p_lower.add_argument("proof", help="Proof source file (.py or .morph)")
    p_lower.add_argument("--statement", default=None, help="Optional statement file (.tex)")
    p_lower.add_argument("--frontend", choices=["tex", "python", "discourse"], default=None)
    p_lower.add_argument("--statement-frontend", choices=["tex", "python", "discourse"], default=None)
    p_lower.add_argument("--json", action="store_true")

    for name, help_text in (
        ("compile", "Compile proof source to standard Lean 4 without invoking Lean verifier"),
        ("verify", "Compile proof source to Lean 4 and verify with Lean kernel + axiom audit"),
    ):
        p = sub.add_parser(name, help=help_text)
        p.add_argument("proof", help="Proof source file (.py or .morph)")
        p.add_argument("--statement", default=None, help="Optional statement file (.tex)")
        p.add_argument("--frontend", choices=["tex", "python", "discourse"], default=None)
        p.add_argument("--statement-frontend", choices=["tex", "python", "discourse"], default=None)
        p.add_argument("--out", default=None, help="Output .lean file path")
        p.add_argument("--profile", choices=["lean-core", "lean-mathlib"], default="lean-core")
        p.add_argument("--diagnostics-out", default=None, help="Optional path to save diagnostics JSON")
        p.add_argument("--json", action="store_true")

    p_explain = sub.add_parser("explain", help="Explain a diagnostics JSON report in mathematical terms")
    p_explain.add_argument("diagnostics_json", help="Path to diagnostics JSON file")

    p_proto = sub.add_parser("protocol", help="Process a local-LLM JSON submission request")
    p_proto.add_argument("request_json", help="Path to JSON submission request")

    #  Reverse Compilation & Exposition Commands
    p_dec = sub.add_parser("decompile", help="Deterministically decompile Lean 4 theorem(s) to TeX/Markdown/JSON")
    p_dec.add_argument("file", nargs="?", default=None, help="Optional .lean file path")
    p_dec.add_argument("--module", default=None, help="Compiled Lean/Mathlib module name")
    p_dec.add_argument("--theorem", default=None, help="Theorem name (or comma-separated names)")
    p_dec.add_argument("--format", choices=["tex", "markdown", "json"], default="tex")
    p_dec.add_argument(
        "--level",
        choices=["statement", "dependency", "structured-proof", "exposition", "audit"],
        default="exposition",
    )
    p_dec.add_argument("--profile", choices=["lean-core", "lean-mathlib"], default="lean-core")
    p_dec.add_argument("--out", default=None, help="Optional output file path")
    p_dec.add_argument("--json", action="store_true")

    p_doc = sub.add_parser("document", help="Generate Level 6 project-level mathematical document from Lean declarations")
    p_doc.add_argument("--file", default=None, help="Input .lean file path")
    p_doc.add_argument("--module", default=None, help="Compiled Lean/Mathlib module")
    p_doc.add_argument("--theorems", default=None, help="Comma-separated theorem names")
    p_doc.add_argument("--root-theorem", default=None, help="Principal theorem name")
    p_doc.add_argument("--title", default="MORPH Verified Mathematical Exposition")
    p_doc.add_argument("--format", choices=["tex", "markdown", "json"], default="tex")
    p_doc.add_argument("--profile", choices=["lean-core", "lean-mathlib"], default="lean-core")
    p_doc.add_argument("--out", default=None, help="Optional output file path")

    p_rt = sub.add_parser("roundtrip", help="Decompile Lean theorem to controlled discourse and verify forward Lean round-trip")
    p_rt.add_argument("file", help="Input .lean file path")
    p_rt.add_argument("--theorem", default=None, help="Target theorem name")
    p_rt.add_argument("--profile", choices=["lean-core", "lean-mathlib"], default="lean-core")
    p_rt.add_argument("--json", action="store_true")

    p_aud = sub.add_parser("audit-exposition", help="Audit a generated TeX/Markdown exposition manifest")
    p_aud.add_argument("doc_file", help="Path to generated .tex or .md exposition")

    p_sync = sub.add_parser("sync", help="Detect stale exposition and classify mathematical changes against Lean")
    p_sync.add_argument("doc_file", help="Path to generated .tex or .md exposition")
    p_sync.add_argument("--file", default=None, help="Optional updated .lean file path")
    p_sync.add_argument("--profile", choices=["lean-core", "lean-mathlib"], default="lean-core")

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    if args.command == "parse":
        return cmd_parse(args)
    if args.command == "lower":
        return cmd_lower(args)
    if args.command == "compile":
        return cmd_compile_or_verify(args, verify=False)
    if args.command == "verify":
        return cmd_compile_or_verify(args, verify=True)
    if args.command == "explain":
        return cmd_explain(args)
    if args.command == "protocol":
        return cmd_protocol(args)
    if args.command == "decompile":
        return cmd_decompile(args)
    if args.command == "document":
        return cmd_document(args)
    if args.command == "roundtrip":
        return cmd_roundtrip(args)
    if args.command == "audit-exposition":
        return cmd_audit_exposition(args)
    if args.command == "sync":
        return cmd_sync(args)
    return 2


if __name__ == "__main__":
    sys.exit(main())
