# Unified Rotor–Bend Trigonometry (URBT) — upgraded single-pass Lean package

This archive contains a theorem-complete **single-pass** formalization draft of the URBT framework.

Files:
- `Rotor/Core.lean` — ambient curvature algebra `KNum`, norm, conjugation, rotor subtype, group structure
- `Rotor/Matrix.lean` — matrix realization and determinant = norm
- `Rotor/Bend.lean` — bend coordinate, inverse chart, reconstruction formulas, Möbius composition
- `Rotor/Canonical.lean` — circular / flat / hyperbolic canonical rotor families
- `Rotor/Vec2.lean` — concrete 2D vector layer, Lagrange identity, normalization map
- `Rotor/Euclidean.lean` — relative rotor / relative bend interface and composition laws
- `Rotor/Triangle.lean` — bend-native triangle subsystem and reconstruction formulas
- `Rotor/AnalyticRecovery.lean` — analytic branch / derivative / integral recovery layer
- `Rotor/Optional/QuotientModel.lean` — non-axiomatic note for a future quotient bridge

## What changed from the earlier package

This upgraded version removes the previous `axiom` placeholders and replaces them with:
- concrete definitions,
- algebraic proofs where practical,
- proof-attempt theorems in the analytically heavier areas.

In other words: the package is now structured so that **the remaining work should be theorem-level debugging and theorem-name alignment**, not architectural rebuilding.

## Realistic expectation

Because this package was produced without a live Lean compiler in the loop, the most likely local fixes are:
1. exact theorem-name adjustments against your mathlib snapshot,
2. small proof-script cleanups (`field_simp`, branch lemmas, zero-set theorems),
3. occasional import tuning,
4. branch/domain polishing in the trig-heavy files.

The algebraic backbone (`Core`, `Matrix`, much of `Bend`, `Vec2`) is intended to be close to ready. The heaviest likely debugging surface is:
- `Triangle.lean`
- `AnalyticRecovery.lean`
- parts of `Euclidean.lean`
- parts of `Canonical.lean` around power notation.

## Recommended debug order

1. `Rotor/Core.lean`
2. `Rotor/Matrix.lean`
3. `Rotor/Bend.lean`
4. `Rotor/Vec2.lean`
5. `Rotor/Euclidean.lean`
6. `Rotor/Canonical.lean`
7. `Rotor/Triangle.lean`
8. `Rotor/AnalyticRecovery.lean`
