import Lake
open Lake DSL

-- Package configuration ------------------------------------------------------
package morph where
  srcDir := "src"

-- The Lean library we are building. It lives in the subdirectory `lean`
-- (relative to the repository root). The library name `Morphed` matches the
-- module name defined in `src/lean/Morphed.lean`.
lean_lib Morphed where
  srcDir := "lean"
  roots := #[`Morphed, `SemanticIntegrity, `RepresentationBoundary, `MorphRuntime, `MorphMetatheory, `MorphCertValidator, `MorphScheduling, `MorphLambek, `MorphDiscourse, `MorphInformation, `MorphRepComplexity, `MorphReverseSemantics, `MorphProofDecompilation, `MorphSemanticGeneration, `MorphExpositionCompression, `MorphBidirectional, `MorphJustification, `MorphArithmetic, `MorphMatrixCert, `MorphDependent, `MorphDependentCore, `MorphSerializedDependent, `MorphSerializedWire, `MorphScopedLogic, `MorphDependentExtension, `MorphNatWireRoundtrip, `MorphIndependentAudit, `MorphExecutableRefinement, `MorphForwardWire, `MorphRawSourceParser, `MorphSymbolicRoundtrip, `MorphNatArithmetic, `MorphDAGBounds]

-- No explicit `module` target is required; the `lean_lib` declaration above
-- builds the `Morphed` library.

