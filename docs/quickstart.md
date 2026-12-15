# Quick start

Build the formal library and run the forward compiler on an included example:

```sh
lake build Morphed
./morph verify examples/forward/pythagorean_cert.py \
  --statement examples/forward/pythagorean_cert.tex
```

Inspect parser output without invoking Lean:

```sh
./morph parse examples/forward/pythagorean_cert.tex --frontend tex --json
```

The CLI supports `parse`, `lower`, `compile`, `verify`, `decompile`,
`roundtrip`, `document`, and `audit-exposition`. Run `./morph --help` or
`./morph <command> --help` for options. Inputs outside the documented front-end
grammar are rejected or retained as opaque syntax; they are not silently
translated into a different proposition.
