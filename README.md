# Unified Rotor-Bend Trigonometry (URBT)

**Historical research draft, not a complete verified formalization.** The repository preserves Christopher Bryan's April 2026 experimental curvature-algebra formalization and a small, separately checked algebraic subset. It does not claim new mathematics, a replacement for established trigonometry, or correctness of the complete historical project.

The draft models pairs (a,b) over the reals with multiplication induced by e^2 = -k and quadratic norm a^2 + k*b^2. The bend chart is b = imag/(1+real) where defined, linked to classical circular, flat and hyperbolic parameterizations. The structure is related to generalized complex numbers, stereographic/Cayley transforms and half-angle identities.

## Verified scope

In `VerifiedCore.lean`, Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` checked four independent declarations: multiplicativity of the norm, associativity of multiplication, unit norm of the rational bend parameterization, and its bend-coordinate inverse. All four depend only on Lean's standard axioms (propext, Classical.choice, Quot.sound); none depends on sorryAx. The checked source is independent of the historical namespace and is not a repair of the entire original project.

Run `lake update`, `lake exe cache get`, and `lake build` using the pinned toolchain and dependency. See `audit/verified-core.log` for the actual Lean output. The exact Lean command in the audit used the pinned Mathlib compiled dependency path, not Lake build; the Lake configuration is supplied for reproduction.

## Historical archive

`historical/original.zip` is the byte-exact recovered archive, SHA-256 `4609121990328a60eaf216b10386751eb1c0a7358996bd44bdb9daf8379ce247`. Its extracted source, original README and build configuration are under `historical/urbt_upgraded/`; they are preserved unmodified for fidelity and not part of the default verified target. The original archive was generated with AI assistance and was explicitly described as uncompiled proof attempts.

The historical Core fails with ten compiler error diagnostics on the pinned Lean/Mathlib combination (see `audit/original-core.log`); remaining modules are not validated. In particular:
- `Triangle.side_ratio_formula` needs a nonzero circumradius assumption: at R=0 the proposed left-hand ratio is zero in Lean's totalized division, while the right-hand ratio is positive.
- The historical analytic recovery existential statements merely provide witnesses to their own defining expressions, not proofs of inverse-function or integral-recovery claims. Domain/branch conditions require genuine proofs.
- A bend chart excludes the antipodal rotor and may require additional nonzero denominators; norm-one closure does not remove these coordinate singularities.

## License

Evaluation-only source-available terms; **not OSI open source**. See LICENSE and NOTICE for scope.
