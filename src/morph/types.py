"""Mathematical type system for MORPH AST and Typed Proof IR.

Supports both `lean-core` (Init/Std + MorphRuntime) and `lean-mathlib` (full Mathlib
algebra, linear algebra, inner product spaces, normed operators, topology, measure theory,
complex numbers, and modular arithmetic).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any


class MathType:
    """Base class for immutable mathematical types."""

    def render_ir(self) -> str:
        raise NotImplementedError

    def render_lean(self, profile: str = "lean-core", real_param: str = "R") -> str:
        raise NotImplementedError

    def to_dict(self) -> dict[str, Any]:
        raise NotImplementedError


@dataclass(frozen=True)
class ScalarType(MathType):
    """Built-in mathematical scalar/logical types: Nat, Int, Rat, Real, Complex, ENNReal, Bool, Prop."""

    name: str

    def render_ir(self) -> str:
        return self.name

    def render_lean(self, profile: str = "lean-core", real_param: str = "R") -> str:
        is_ml = profile in {"mathlib", "lean-mathlib"}
        if self.name == "Real":
            return "ℝ" if is_ml else real_param
        if self.name == "Complex":
            return "ℂ" if is_ml else "Complex"
        if self.name == "ENNReal":
            return "ENNReal"
        return self.name

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "ScalarType", "name": self.name}

    def __str__(self) -> str:
        return self.name


@dataclass(frozen=True)
class SetType(MathType):
    """Mathematical set over an element type `elem`."""

    elem: MathType

    def render_ir(self) -> str:
        return f"Set[{self.elem.render_ir()}]"

    def render_lean(self, profile: str = "lean-core", real_param: str = "R") -> str:
        inner = self.elem.render_lean(profile, real_param)
        if profile in {"mathlib", "lean-mathlib"}:
            return f"Set {inner}"
        return f"({inner} → Prop)"

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "SetType", "elem": self.elem.to_dict()}

    def __str__(self) -> str:
        return self.render_ir()


@dataclass(frozen=True)
class Mat2Type(MathType):
    """Exact 2x2 matrix over scalar ring/field `elem` (`lean-core` & `lean-mathlib`)."""

    elem: MathType

    def render_ir(self) -> str:
        return f"Mat2[{self.elem.render_ir()}]"

    def render_lean(self, profile: str = "lean-core", real_param: str = "R") -> str:
        inner = self.elem.render_lean(profile, real_param)
        if profile in {"mathlib", "lean-mathlib"}:
            return f"Matrix (Fin 2) (Fin 2) {inner}"
        return f"Morph.Mat2 {inner}"

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "Mat2Type", "elem": self.elem.to_dict()}

    def __str__(self) -> str:
        return self.render_ir()


@dataclass(frozen=True)
class MatrixType(MathType):
    """General square matrix `Matrix (Fin n) (Fin n) elem` (dependent on dimension `dim`)."""

    dim: str  # variable name or integer literal string
    elem: MathType

    def render_ir(self) -> str:
        return f"Matrix[{self.dim}, {self.elem.render_ir()}]"

    def render_lean(self, profile: str = "lean-core", real_param: str = "R") -> str:
        inner = self.elem.render_lean(profile, real_param)
        return f"Matrix (Fin {self.dim}) (Fin {self.dim}) {inner}"

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "MatrixType", "dim": self.dim, "elem": self.elem.to_dict()}

    def __str__(self) -> str:
        return self.render_ir()


@dataclass(frozen=True)
class ZModType(MathType):
    """Modular arithmetic ring `ZMod n`."""

    modulus: str

    def render_ir(self) -> str:
        return f"ZMod[{self.modulus}]"

    def render_lean(self, profile: str = "lean-core", real_param: str = "R") -> str:
        return f"ZMod {self.modulus}"

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "ZModType", "modulus": self.modulus}


@dataclass(frozen=True)
class FnType(MathType):
    """Mathematical function type `domain -> codomain`."""

    domain: MathType
    codomain: MathType

    def render_ir(self) -> str:
        return f"({self.domain.render_ir()} -> {self.codomain.render_ir()})"

    def render_lean(self, profile: str = "lean-core", real_param: str = "R") -> str:
        d = self.domain.render_lean(profile, real_param)
        c = self.codomain.render_lean(profile, real_param)
        return f"({d} → {c})"

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "FnType",
            "domain": self.domain.to_dict(),
            "codomain": self.codomain.to_dict(),
        }

    def __str__(self) -> str:
        return self.render_ir()


@dataclass(frozen=True)
class ModuleFinrank:
    """The exact `Module.finrank k k'` bound plus its resolved instance binders."""

    domain: MathType
    codomain: MathType
    instance_binders: tuple[str, ...]
    instance_terms: tuple[str, ...] = ()

    def render_ir(self) -> str:
        return f"Module.finrank({self.domain.render_ir()}, {self.codomain.render_ir()})"

    def render_lean(self, profile: str = "lean-core", real_param: str = "R") -> str:
        domain = self.domain.render_lean(profile, real_param)
        codomain = self.codomain.render_lean(profile, real_param)
        if len(self.instance_terms) == 3:
            instances = " ".join(self.instance_terms)
            return f"(@Module.finrank {domain} {codomain} {instances})"
        return f"Module.finrank {domain} {codomain}"

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "ModuleFinrank",
            "domain": self.domain.to_dict(),
            "codomain": self.codomain.to_dict(),
            "instance_binders": list(self.instance_binders),
            "instance_terms": list(self.instance_terms),
        }


@dataclass(frozen=True)
class FinIndexType(MathType):
    """`Fin n` when `n` is either a literal or a validated supported bound."""

    bound: int | ModuleFinrank

    def render_ir(self) -> str:
        value = self.bound if isinstance(self.bound, int) else self.bound.render_ir()
        return f"Fin({value})"

    def render_lean(self, profile: str = "lean-core", real_param: str = "R") -> str:
        value = (
            str(self.bound)
            if isinstance(self.bound, int)
            else self.bound.render_lean(profile, real_param)
        )
        return f"(Fin ({value}))"

    def to_dict(self) -> dict[str, Any]:
        value = self.bound if isinstance(self.bound, int) else self.bound.to_dict()
        return {"kind": "FinIndexType", "bound": value}


@dataclass(frozen=True)
class FinsuppType(MathType):
    """Finite-support functions `index →₀ value`."""

    index_type: MathType
    value_type: MathType
    instance_binders: tuple[str, ...] = ()
    zero_instance_term: str | None = None

    def render_ir(self) -> str:
        return f"Finsupp({self.index_type.render_ir()}, {self.value_type.render_ir()})"

    def render_lean(self, profile: str = "lean-core", real_param: str = "R") -> str:
        index = self.index_type.render_lean(profile, real_param)
        value = self.value_type.render_lean(profile, real_param)
        if self.zero_instance_term is not None:
            return f"(@Finsupp {index} ({value}) {self.zero_instance_term})"
        return f"({index} →₀ {value})"

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "FinsuppType",
            "index": self.index_type.to_dict(),
            "value": self.value_type.to_dict(),
            "instance_binders": list(self.instance_binders),
            "zero_instance_term": self.zero_instance_term,
        }


@dataclass(frozen=True)
class SpaceType(MathType):
    """Abstract algebraic/topological/analytic space parameter (`E`, `V`, `G`, `X`).

    `structure_kind`:
      - "VectorSpace"        -> `[AddCommGroup V] [Module ℝ V]`
      - "InnerProductSpace"  -> `[NormedAddCommGroup E] [InnerProductSpace ℝ E]`
      - "FiniteInnerSpace"   -> `[NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]`
      - "NormedSpace"        -> `[NormedAddCommGroup E] [NormedSpace ℝ E]`
      - "Group"              -> `[Group G]`
      - "CommRing"           -> `[CommRing R]`
      - "MeasureSpace"       -> `[MeasurableSpace X]`
    """

    name: str
    structure_kind: str

    def render_ir(self) -> str:
        return f"{self.structure_kind}({self.name})"

    def render_lean(self, profile: str = "lean-core", real_param: str = "R") -> str:
        return self.name

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "SpaceType", "name": self.name, "structure_kind": self.structure_kind}


@dataclass(frozen=True)
class UniverseType(MathType):
    """A Lean sort rendered with the exact universe level retained by extraction."""

    lean_type: str

    def render_ir(self) -> str:
        return self.lean_type

    def render_lean(self, profile: str = "lean-core", real_param: str = "R") -> str:
        return self.lean_type

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "UniverseType", "lean_type": self.lean_type}


@dataclass(frozen=True)
class LeanTypeExpr(MathType):
    """A narrow exact Lean type expression retained by reverse decoding."""

    lean_expression: str
    source_head: str

    def render_ir(self) -> str:
        return f"LeanType({self.source_head})"

    def render_lean(self, profile: str = "lean-core", real_param: str = "R") -> str:
        return self.lean_expression

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "LeanTypeExpr",
            "source_head": self.source_head,
            "lean_expression": self.lean_expression,
        }


@dataclass(frozen=True)
class LinearMapType(MathType):
    """Linear map `V →ₗ[ring] W`."""

    ring: MathType
    domain: MathType
    codomain: MathType

    def render_ir(self) -> str:
        return f"LinearMap[{self.ring.render_ir()}, {self.domain.render_ir()}, {self.codomain.render_ir()}]"

    def render_lean(self, profile: str = "lean-core", real_param: str = "R") -> str:
        r = self.ring.render_lean(profile, real_param)
        d = self.domain.render_lean(profile, real_param)
        c = self.codomain.render_lean(profile, real_param)
        return f"({d} →ₗ[{r}] {c})"

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "LinearMapType",
            "ring": self.ring.to_dict(),
            "domain": self.domain.to_dict(),
            "codomain": self.codomain.to_dict(),
        }


@dataclass(frozen=True)
class BoundedLinearMapType(MathType):
    """Continuous/bounded linear operator `E →L[ℝ] F`."""

    domain: MathType
    codomain: MathType

    def render_ir(self) -> str:
        return f"BoundedLinearMap[{self.domain.render_ir()}, {self.codomain.render_ir()}]"

    def render_lean(self, profile: str = "lean-core", real_param: str = "R") -> str:
        d = self.domain.render_lean(profile, real_param)
        c = self.codomain.render_lean(profile, real_param)
        return f"({d} →L[ℝ] {c})"

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "BoundedLinearMapType",
            "domain": self.domain.to_dict(),
            "codomain": self.codomain.to_dict(),
        }


@dataclass(frozen=True)
class GroupHomType(MathType):
    """Group homomorphism `G →* H`."""

    domain: MathType
    codomain: MathType

    def render_ir(self) -> str:
        return f"GroupHom[{self.domain.render_ir()}, {self.codomain.render_ir()}]"

    def render_lean(self, profile: str = "lean-core", real_param: str = "R") -> str:
        d = self.domain.render_lean(profile, real_param)
        c = self.codomain.render_lean(profile, real_param)
        return f"({d} →* {c})"

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": "GroupHomType",
            "domain": self.domain.to_dict(),
            "codomain": self.codomain.to_dict(),
        }


@dataclass(frozen=True)
class SubspaceType(MathType):
    """Closed/orthogonal-projection-capable subspace `Submodule ℝ E`."""

    space: MathType
    complete: bool = True

    def render_ir(self) -> str:
        return f"Subspace[{self.space.render_ir()}]"

    def render_lean(self, profile: str = "lean-core", real_param: str = "R") -> str:
        return f"Submodule ℝ {self.space.render_lean(profile, real_param)}"

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "SubspaceType", "space": self.space.to_dict(), "complete": self.complete}


@dataclass(frozen=True)
class MeasureType(MathType):
    """Measure on measurable space `X` (`MeasureTheory.Measure X`)."""

    space: MathType

    def render_ir(self) -> str:
        return f"Measure[{self.space.render_ir()}]"

    def render_lean(self, profile: str = "lean-core", real_param: str = "R") -> str:
        return f"MeasureTheory.Measure {self.space.render_lean(profile, real_param)}"

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "MeasureType", "space": self.space.to_dict()}


@dataclass(frozen=True)
class UnknownType(MathType):
    """Unresolved type metavariable (must be resolved before PROVED)."""

    hint: str = "?"

    def render_ir(self) -> str:
        return f"?{self.hint}"

    def render_lean(self, profile: str = "lean-core", real_param: str = "R") -> str:
        return "_"

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "UnknownType", "hint": self.hint}


NAT = ScalarType("Nat")
INT = ScalarType("Int")
RAT = ScalarType("Rat")
REAL = ScalarType("Real")
COMPLEX = ScalarType("Complex")
ENNREAL = ScalarType("ENNReal")
BOOL = ScalarType("Bool")
PROP = ScalarType("Prop")

NUMERIC_RANK = {
    NAT: 0,
    INT: 1,
    RAT: 2,
    REAL: 3,
    COMPLEX: 4,
}

FIELD_TYPES = frozenset({RAT, REAL, COMPLEX})
RING_TYPES = frozenset({INT, RAT, REAL, COMPLEX})
ORDERED_NUMERIC_TYPES = frozenset({NAT, INT, RAT, REAL, ENNREAL})


def is_numeric(ty: MathType) -> bool:
    return ty in NUMERIC_RANK or isinstance(ty, ZModType) or (
        isinstance(ty, SpaceType) and ty.structure_kind == "CommRing"
    )


def is_ordered_numeric(ty: MathType) -> bool:
    return ty in ORDERED_NUMERIC_TYPES


def is_exact_ring(ty: MathType) -> bool:
    return ty in RING_TYPES or isinstance(ty, ZModType) or (
        isinstance(ty, SpaceType) and ty.structure_kind == "CommRing"
    )


def is_field(ty: MathType) -> bool:
    return ty in FIELD_TYPES


def can_widen_numeric(src: MathType, dst: MathType) -> bool:
    if src == dst:
        return True
    if src in NUMERIC_RANK and dst in NUMERIC_RANK:
        return NUMERIC_RANK[src] <= NUMERIC_RANK[dst]
    return False


def common_numeric_type(t1: MathType, t2: MathType) -> MathType | None:
    if t1 == t2 and (is_numeric(t1) or t1 == ENNREAL):
        return t1
    if t1 in NUMERIC_RANK and t2 in NUMERIC_RANK:
        return t1 if NUMERIC_RANK[t1] >= NUMERIC_RANK[t2] else t2
    if isinstance(t1, ZModType) and t2 in {NAT, INT}:
        return t1
    if isinstance(t2, ZModType) and t1 in {NAT, INT}:
        return t2
    if isinstance(t1, SpaceType) and t1.structure_kind == "CommRing" and t2 in {NAT, INT}:
        return t1
    if isinstance(t2, SpaceType) and t2.structure_kind == "CommRing" and t1 in {NAT, INT}:
        return t2
    return None


def parse_type_name(name: str) -> MathType | None:
    normalized = name.strip()
    mapping: dict[str, MathType] = {
        "Nat": NAT,
        "nat": NAT,
        "ℕ": NAT,
        "N": NAT,
        "Int": INT,
        "int": INT,
        "ℤ": INT,
        "Z": INT,
        "Rat": RAT,
        "rat": RAT,
        "ℚ": RAT,
        "Q": RAT,
        "Real": REAL,
        "real": REAL,
        "ℝ": REAL,
        "R": REAL,
        "Complex": COMPLEX,
        "ℂ": COMPLEX,
        "ENNReal": ENNREAL,
        "Bool": BOOL,
        "bool": BOOL,
        "Prop": PROP,
        "prop": PROP,
        # Conventional abstract space identifiers for concise Mathlib proofs
        "VecSpace": SpaceType("V", "VectorSpace"),
        "VecSpaceW": SpaceType("W", "VectorSpace"),
        "InnerSpace": SpaceType("E", "InnerProductSpace"),
        "FinInnerSpace": SpaceType("E", "FiniteInnerSpace"),
        "NormedSpace": SpaceType("E", "NormedSpace"),
        "NormedSpaceF": SpaceType("F", "NormedSpace"),
        "NormedSpaceG": SpaceType("G", "NormedSpace"),
        "GroupG": SpaceType("G", "Group"),
        "GroupH": SpaceType("H", "Group"),
        "RingR": SpaceType("R", "CommRing"),
        "MeasSpaceX": SpaceType("X", "MeasureSpace"),
    }
    return mapping.get(normalized)


def uses_real_type(ty: MathType) -> bool:
    if ty == REAL:
        return True
    if isinstance(ty, (SetType, Mat2Type, MatrixType)):
        return uses_real_type(ty.elem)
    if isinstance(ty, FnType):
        return uses_real_type(ty.domain) or uses_real_type(ty.codomain)
    if isinstance(ty, LinearMapType):
        return uses_real_type(ty.ring) or uses_real_type(ty.domain) or uses_real_type(ty.codomain)
    if isinstance(ty, (BoundedLinearMapType, SubspaceType)):
        return True
    if isinstance(ty, SpaceType) and ty.structure_kind in {
        "VectorSpace",
        "InnerProductSpace",
        "FiniteInnerSpace",
        "NormedSpace",
    }:
        return True
    return False
