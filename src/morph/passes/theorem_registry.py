"""Environment-aware Lean / Mathlib theorem registry backed by `EnvironmentLinker`.

Preserves all verified Round 1 `lean-core` (`MorphRuntime` / `Init`) theorems while
supporting `lean-mathlib` profile linking against the live Mathlib environment.
Never fabricates declaration names.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

from ..env_config import (
    LeanEnvironmentInfo,
    PROFILE_CORE,
    PROFILE_MATHLIB,
    resolve_environment,
)
from .linker import EnvironmentLinker, LinkedCandidate, LinkerQuery


@dataclass(frozen=True)
class TheoremEntry:
    morph_name: str
    lean_name: str
    arity: int
    domain: str
    module: str
    description: str
    verified_in_env: bool = True
    # How this entry was obtained: "static" (registered at construction),
    # "env_index" (exact name in the persistent environment index, verified
    # under its indexed declaring module), "live_lean" (legacy per-import-set
    # elaboration), "concept_linker" (concept-query fallback).
    retrieval_source: str = "static"


class TheoremRegistry:
    """Resolves mathematical theorem concepts against the active Lean/Mathlib environment."""

    def __init__(
        self,
        repo_root: Path | None = None,
        profile: str | None = None,
    ) -> None:
        self.repo_root = (repo_root or Path.cwd()).resolve()
        self.env_info: LeanEnvironmentInfo = resolve_environment(self.repo_root, profile=profile)
        self.profile = self.env_info.profile
        self.has_mathlib = self.env_info.mathlib_available and self.profile == PROFILE_MATHLIB
        self.linker = EnvironmentLinker(
            self.env_info,
            cache_dir=self.repo_root / ".morph_cache",
        )
        self._entries: dict[str, TheoremEntry] = {}
        self._register_core_entries()
        if self.has_mathlib:
            self._register_mathlib_concept_specs()

    def _register_core_entries(self) -> None:
        entries = [
            TheoremEntry("sq_nonneg", "Morph.sq_nonneg", 1, "ordered_field", "MorphRuntime", "0 <= x^2 in any ordered field"),
            TheoremEntry("mul_self_nonneg", "Morph.mul_self_nonneg", 1, "ordered_field", "MorphRuntime", "0 <= x * x"),
            TheoremEntry("sub_sq_expand", "Morph.sub_sq_expand", 2, "ordered_field", "MorphRuntime", "(a - b)^2 = a^2 - 2ab + b^2"),
            TheoremEntry("add_sq_expand", "Morph.add_sq_expand", 2, "ordered_field", "MorphRuntime", "(a + b)^2 = a^2 + 2ab + b^2"),
            TheoremEntry("am_gm_two", "Morph.am_gm_two", 2, "ordered_field", "MorphRuntime", "2ab <= a^2 + b^2"),
            TheoremEntry("four_mul_le_add_sq", "Morph.four_mul_le_add_sq", 2, "ordered_field", "MorphRuntime", "4ab <= (a + b)^2"),
            TheoremEntry("sum_sq_nonneg", "Morph.sum_sq_nonneg", 2, "ordered_field", "MorphRuntime", "0 <= a^2 + b^2"),
            TheoremEntry("div_mul_cancel", "Morph.div_mul_cancel", 1, "ordered_field", "MorphRuntime", "(a / b) * b = a given b != 0"),
            TheoremEntry("pos_mul_pos", "Morph.pos_mul_pos", 2, "ordered_field", "MorphRuntime", "0 < a -> 0 < b -> 0 < a * b"),
            TheoremEntry("div_pos_of_pos", "Morph.div_pos_of_pos", 2, "ordered_field", "MorphRuntime", "0 < a -> 0 < b -> 0 < a / b"),
            TheoremEntry("ne_zero_of_pos", "Morph.ne_zero_of_pos", 1, "ordered_field", "MorphRuntime", "0 < a -> a != 0"),
            TheoremEntry("int_sq_nonneg", "Morph.int_sq_nonneg", 1, "int", "MorphRuntime", "0 <= x^2 over Int"),
            TheoremEntry("int_am_gm_two", "Morph.int_am_gm_two", 2, "int", "MorphRuntime", "2ab <= a^2 + b^2 over Int"),
            TheoremEntry("gauss_sum_nat", "Morph.gauss_sum_nat", 1, "sum", "MorphRuntime", "2 * sum_{i=0}^n i = n * (n + 1)"),
            TheoremEntry("finSumNat_add", "Morph.finSumNat_add", 3, "sum", "MorphRuntime", "sum (f + g) = sum f + sum g"),
            TheoremEntry("finSumNat_const", "Morph.finSumNat_const", 2, "sum", "MorphRuntime", "sum c = (n + 1) * c"),
            TheoremEntry("det_mul", "Morph.Mat2.det_mul", 2, "matrix", "MorphRuntime", "det(A * B) = det(A) * det(B)"),
            TheoremEntry("trace_add", "Morph.Mat2.trace_add", 2, "matrix", "MorphRuntime", "trace(A + B) = trace(A) + trace(B)"),
            TheoremEntry("trace_mul_comm", "Morph.Mat2.trace_mul_comm", 2, "matrix", "MorphRuntime", "trace(A * B) = trace(B * A)"),
            TheoremEntry("transpose_transpose", "Morph.Mat2.transpose_transpose", 1, "matrix", "MorphRuntime", "transpose(transpose(A)) = A"),
            TheoremEntry("det_transpose", "Morph.Mat2.det_transpose", 1, "matrix", "MorphRuntime", "det(transpose(A)) = det(A)"),
            TheoremEntry("nat_add_comm", "Nat.add_comm", 2, "nat", "Init", "a + b = b + a over Nat"),
            TheoremEntry("int_add_comm", "Int.add_comm", 2, "int", "Init", "a + b = b + a over Int"),
        ]
        for e in entries:
            self._entries[e.morph_name] = e
            self._entries[e.lean_name] = e

    def _register_mathlib_concept_specs(self) -> None:
        """Semantic concept queries resolved lazily against the live Mathlib environment via `EnvironmentLinker`."""
        self._mathlib_queries: dict[str, LinkerQuery] = {
            "cauchy_schwarz": LinkerQuery(
                concepts=("abs_real_inner", "norm"),
                relation="≤",
                imports=("Mathlib.Analysis.InnerProductSpace.Basic",),
                required_typeclasses=("InnerProductSpace",),
            ),
            "cauchy_schwarz_sq": LinkerQuery(
                concepts=("real_inner_mul_inner_self_le",),
                relation="≤",
                imports=("Mathlib.Analysis.InnerProductSpace.Basic",),
                required_typeclasses=("InnerProductSpace",),
            ),
            "matrix_det_mul": LinkerQuery(
                concepts=("det_mul",),
                relation="=",
                namespaces=("Matrix",),
                imports=("Mathlib.LinearAlgebra.Matrix.Determinant.Basic",),
                required_typeclasses=("CommRing",),
            ),
            "linear_map_add": LinkerQuery(
                concepts=("map_add",),
                relation="=",
                imports=("Mathlib.Algebra.Module.LinearMap.Defs",),
            ),
            "monoid_hom_mul": LinkerQuery(
                concepts=("map_mul",),
                relation="=",
                imports=("Mathlib.Algebra.Group.Hom.Defs",),
            ),
            "op_norm_le": LinkerQuery(
                concepts=("le_opNorm",),
                relation="≤",
                namespaces=("ContinuousLinearMap",),
                imports=("Mathlib.Analysis.Normed.Operator.Basic",),
            ),
            "op_norm_comp_le": LinkerQuery(
                concepts=("opNorm_comp_le",),
                relation="≤",
                namespaces=("ContinuousLinearMap",),
                imports=("Mathlib.Analysis.Normed.Operator.Basic",),
            ),
            "orthogonal_proj_idempotent": LinkerQuery(
                concepts=("orthogonalProjection", "id"),
                relation="=",
                imports=("Mathlib.Analysis.InnerProductSpace.Projection.Basic",),
            ),
            "continuous_add": LinkerQuery(
                concepts=("Continuous", "add"),
                relation="Continuous",
                imports=("Mathlib.Topology.Algebra.Group.Basic",),
            ),
            "measure_mono": LinkerQuery(
                concepts=("measure_mono",),
                relation="≤",
                imports=("Mathlib.MeasureTheory.Measure.MeasureSpaceDef",),
            ),
            "complex_conj_mul": LinkerQuery(
                concepts=("mul_conj",),
                relation="=",
                namespaces=("Complex",),
                imports=("Mathlib.Data.Complex.Basic",),
            ),
            "finset_sum_add": LinkerQuery(
                concepts=("sum_add_distrib",),
                relation="=",
                namespaces=("Finset",),
                imports=("Mathlib.Algebra.BigOperators.Group.Finset.Basic",),
            ),
        }

    def resolve_concept_in_env(self, concept_name: str) -> list[LinkedCandidate]:
        """Resolve a mathematical concept against the live Lean/Mathlib environment.

        Curated concept queries take precedence. Otherwise the persistent
        environment index supplies a single verified exact-name candidate
        (the Lean kernel remains the backstop for any imperfect match).
        """
        if self.has_mathlib and hasattr(self, "_mathlib_queries") and concept_name in self._mathlib_queries:
            return self.linker.search_candidates(self._mathlib_queries[concept_name])
        if self.has_mathlib:
            idx = self.linker.get_index()
            if idx is not None:
                for h in idx.search((concept_name,), limit=1):
                    if not h.row.module:
                        continue
                    cand = self.linker.verify_declaration_exists(h.row.name, (h.row.module,))
                    if cand is not None:
                        return [cand]
        return []

    # Round 6 (OB trust-boundary fix): import candidates used to resolve MORPH-local
    # (`MorphRuntime`) theorem names against the LIVE Mathlib environment. The
    # `MorphRuntime` module does not exist in the Mathlib workspace target environment,
    # so emitting `Morph.*` names under `lean-mathlib` produced sorryAx-dependent
    # artifacts. Such names are now resolved live or fail honestly (never fabricated).
    _LIVE_IMPORT_CANDIDATES: dict[str, tuple[str, ...]] = {
        "ordered_field": ("Mathlib.Data.Real.Basic",),
        "int": ("Mathlib.Data.Int.Order.Basic", "Mathlib.Data.Real.Basic"),
        "matrix": ("Mathlib.LinearAlgebra.Matrix.Determinant.Basic",),
        "sum": ("Mathlib.Algebra.BigOperators.Group.Finset.Basic",),
    }

    def resolve(self, name: str) -> TheoremEntry | None:
        entry = self._entries.get(name)
        if self.has_mathlib:
            if entry is not None and entry.module != "MorphRuntime":
                return entry
            live = self._resolve_live_mathlib(name, entry)
            if live is not None:
                return live
            if entry is not None:
                # Honest failure: the static MorphRuntime name is unavailable in the
                # Mathlib workspace profile; emitting it would be fabrication.
                return None
            cands = self.resolve_concept_in_env(name)
            if cands:
                top = cands[0]
                return TheoremEntry(
                    morph_name=name,
                    lean_name=top.lean_name,
                    arity=top.arity,
                    domain="mathlib",
                    module=top.import_module or "Mathlib",
                    description=top.signature,
                    verified_in_env=top.verified_in_env,
                    retrieval_source="concept_linker",
                )
            return None
        if entry is not None:
            return entry
        return None

    def _resolve_live_mathlib(
        self, name: str, entry: TheoremEntry | None
    ) -> TheoremEntry | None:
        """Resolve `name` against the live Mathlib environment (exact-name lookup, disk-cached).

        The persistent environment index (when available) supplies the exact
        declaring module even outside the legacy domain-mapped import sets;
        the live elaborator still supplies the signature and remains the
        backstop for existence. A degraded candidate (existence indexed but
        elaboration unavailable) yields an honest structural entry, never a
        fabricated signature.
        """
        idx = self.linker.get_index()
        if idx is not None:
            row = idx.lookup(name)
            if row is not None and row.module:
                cand = self.linker.verify_declaration_exists(name, (row.module,))
                if cand is not None and cand.signature:
                    return TheoremEntry(
                        morph_name=name,
                        lean_name=cand.lean_name,
                        arity=row.arity,
                        domain="mathlib-live",
                        module=cand.import_module or row.module,
                        description=cand.signature,
                        verified_in_env=cand.verified_in_env,
                        retrieval_source="env_index",
                    )
                if cand is not None:
                    return TheoremEntry(
                        morph_name=name,
                        lean_name=name,
                        arity=row.arity,
                        domain="mathlib-live",
                        module=row.module,
                        description=(
                            f"indexed theorem declared in {row.module}"
                            + (f"; conclusion relation {row.relation}" if row.relation and row.relation != "?" else "")
                            + (f"; instance binders {', '.join(row.typeclasses)}" if row.typeclasses else "")
                            + f"; {row.arity} explicit binder(s)"
                            + "; signature elaboration unavailable — structural description only"
                        ),
                        verified_in_env=True,
                        retrieval_source="env_index",
                    )
                # cand is None: index/environment disagreement or elaboration
                # error; fall through to legacy resolution (honest UNKNOWN if
                # nothing resolves).
        candidates: list[tuple[str, ...]] = []
        if entry is not None:
            candidates.append(self._LIVE_IMPORT_CANDIDATES.get(entry.domain, ()))
        candidates.append(("Mathlib.Data.Real.Basic",))
        seen: set[tuple[str, ...]] = set()
        for imps in candidates:
            if imps in seen:
                continue
            seen.add(imps)
            cand = self.linker.verify_declaration_exists(name, imps)
            if cand is not None:
                return TheoremEntry(
                    morph_name=name,
                    lean_name=cand.lean_name,
                    arity=0,
                    domain="mathlib-live",
                    module=cand.import_module or imps[0],
                    description=cand.signature,
                    verified_in_env=cand.verified_in_env,
                    retrieval_source="live_lean",
                )
        return None

    def describe_theorem(self, name: str) -> str:
        """Human-readable description of a resolved theorem, retrieved from the environment.

        Distinguishes exact theorem retrieval from new proof construction:
        the statement is read back from the pinned Lean/Mathlib environment
        (elaborated type decoded through the reverse compiler's semantic
        interpreter). MORPH neither constructed nor re-proved it, and never
        fabricates a description for an unresolved name.
        """
        entry = self.resolve(name)
        if entry is None:
            return (
                f"UNKNOWN THEOREM — `{name}` could not be resolved in the active "
                f"Lean environment (profile `{self.profile}`). No description is "
                "available; MORPH will not fabricate one."
            )
        header = (
            f"EXACT THEOREM RETRIEVAL — {entry.lean_name}\n"
            "Retrieved from the pinned Lean/Mathlib environment; MORPH did not "
            "construct, re-prove, or modify this statement.\n"
            f"Module: {entry.module or '?'} · retrieval source: {entry.retrieval_source}"
            f" · verified in environment: {entry.verified_in_env}"
        )
        if not self.has_mathlib or entry.module in ("MorphRuntime", "Init", ""):
            return header + f"\nStatement (registry): {entry.description}"
        try:
            from ..ast_nodes import format_prop
            from ..reverse.expression_decoder import decode_lean_declaration
            from ..reverse.lean_environment import extract_declarations

            extracted = extract_declarations(
                [entry.lean_name],
                self.repo_root,
                profile=PROFILE_MATHLIB,
                imports=[entry.module] if entry.module else [],
                value_depth=1,
                timeout=120,
            )
        except Exception as exc:  # extraction is best-effort; resolution already succeeded
            return header + (
                f"\nStatement (registry): {entry.description}"
                f"\n(extraction unavailable: {exc})"
            )
        if not extracted:
            return header + f"\nStatement (registry): {entry.description}\n(extraction returned nothing)"
        decl = extracted[0]
        axioms = ", ".join(decl.axioms) if decl.axioms else "none (axiom-free)"
        classical = " · classical (Classical.choice)" if decl.is_classical else ""
        if not decl.ok:
            return (
                header
                + f"\nType (as printed by Lean):\n  {decl.type_pp}"
                + f"\nNote: extraction failed ({decl.error or 'unknown'}); the printed type above is raw Lean, not a certified decoding."
                + f"\nKernel axioms relied on: {axioms}{classical}"
            )
        dec = decode_lean_declaration(decl)
        if dec.fully_decoded:
            lines = [header]
            if dec.type_params:
                lines.append("Type parameters: " + ", ".join(f"{n} : {s}" for n, s in dec.type_params))
            if dec.typeclass_constraints:
                lines.append("Typeclass constraints: " + ", ".join(c.render_ir() for c in dec.typeclass_constraints))
            if dec.binders:
                lines.append("Variables: " + ", ".join(f"{b.name} : {b.ty.render_ir()}" for b in dec.binders))
            if dec.assumptions:
                lines.append("Assumptions:")
                lines.extend(f"  {a.name}: {format_prop(a.prop)}" for a in dec.assumptions)
            lines.append("Conclusion: " + format_prop(dec.conclusion))
            lines.append(f"Kernel axioms relied on: {axioms}{classical}")
            return "\n".join(lines)
        lines = [header]
        lines.append(f"Type (as printed by Lean):\n  {decl.type_pp}")
        if dec.opaque_terms:
            lines.append("Undecoded terms: " + ", ".join(dec.opaque_terms))
        if dec.semantic_hazards:
            lines.append("Semantic hazards: " + ", ".join(dec.semantic_hazards))
        lines.append(
            "Note: this statement lies outside MORPH's certified decoding fragment; "
            "the raw Lean type above is shown instead of a semantic rendering. No "
            "mathematical content is asserted beyond the printed type."
        )
        lines.append(f"Kernel axioms relied on: {axioms}{classical}")
        return "\n".join(lines)

    def list_theorems(self) -> list[TheoremEntry]:
        seen: set[str] = set()
        out: list[TheoremEntry] = []
        for e in self._entries.values():
            if e.morph_name not in seen:
                seen.add(e.morph_name)
                out.append(e)
        return out
