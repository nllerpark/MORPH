# Suite B — Expanding Mathematical Coverage

Development-time problems exercising newly added compiler capabilities
(arithmetic certificates, case analysis/induction, matrices/linear maps,
normed/inner-product structures, TeX frontend, parser certificates, ...).

Rules:

- Problems here are built while the compiler develops; they are coverage
  evidence, not independent evaluation.
- Each capability adds a problem file with: statement (TeX), expected
  frontend support status, and the kernel-verified target if one exists.
- Results must state which compiler capabilities were live; no claim of
  held-out independence may be made from this directory.
- Benchmark-specific lowering rules keyed to individual problems are forbidden;
  mechanisms must be general.
