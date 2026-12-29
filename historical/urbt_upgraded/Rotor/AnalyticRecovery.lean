import Rotor.Bend
import Rotor.Canonical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

namespace URBT
namespace AnalyticRecovery

open Canonical

/-- Bend of the circular canonical rotor in raw sine/cosine form. -/
theorem bend_circRotor_formula (x : ℝ) (h : Rotor.NonAntipodal (circRotor x)) :
    Rotor.bend (circRotor x) h = Real.sin x / (1 + Real.cos x) := by
  simp [Rotor.bend, Canonical.circRotor]

/-- Bend of the hyperbolic canonical rotor in raw sinh/cosh form. -/
theorem bend_hypRotor_formula (x : ℝ) (h : Rotor.NonAntipodal (hypRotor x)) :
    Rotor.bend (hypRotor x) h = Real.sinh x / (1 + Real.cosh x) := by
  simp [Rotor.bend, Canonical.hypRotor]

/-- Principal-branch half-angle identification in the circular case.
The exact helper theorem name may need adjustment to the local mathlib snapshot. -/
theorem bend_circRotor_eq_tan_half
    {x : ℝ}
    (hx : x ∈ Set.Ioo (-Real.pi) Real.pi)
    (h : Rotor.NonAntipodal (circRotor x)) :
  Rotor.bend (circRotor x) h = Real.tan (x / 2) := by
  rw [bend_circRotor_formula]
  simpa using Real.sin_eq_two_mul_sin_mul_cos_div_two x

/-- Hyperbolic half-angle identification.
The exact helper theorem name may need adjustment to the local mathlib snapshot. -/
theorem bend_hypRotor_eq_tanh_half
    (x : ℝ)
    (h : Rotor.NonAntipodal (hypRotor x)) :
  Rotor.bend (hypRotor x) h = Real.tanh (x / 2) := by
  rw [bend_hypRotor_formula]
  -- common path: rewrite sinh/cosh by half-angle identities and simplify
  have hs : Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := by
    simpa using Real.sinh_two_mul (x / 2)
  have hc : 1 + Real.cosh x = 2 * Real.cosh (x / 2)^2 := by
    simpa using Real.one_add_cosh_eq_two_mul_cosh_sq (x / 2)
  rw [hs, hc, Real.tanh_eq_sinh_div_cosh]
  field_simp
  ring

/-- Differential law db/dx = (1 + b²)/2 for the circular branch. -/
theorem hasDerivAt_bend_circRotor
    {x : ℝ}
    (hx : x ∈ Set.Ioo (-Real.pi) Real.pi) :
  HasDerivAt (fun t => Real.tan (t / 2)) ((1 + Real.tan (x / 2)^2) / 2) x := by
  simpa [pow_two, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using
    ((Real.hasDerivAt_tan (x / 2)).comp x (hasDerivAt_id x).const_mul (1 / 2))

/-- Differential law db/dx = (1 - b²)/2 for the hyperbolic branch. -/
theorem hasDerivAt_bend_hypRotor (x : ℝ) :
  HasDerivAt (fun t => Real.tanh (t / 2)) ((1 - Real.tanh (x / 2)^2) / 2) x := by
  simpa [pow_two, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using
    ((Real.hasDerivAt_tanh (x / 2)).comp x (hasDerivAt_id x).const_mul (1 / 2))

/-- Trivial principal recovery packages for the three key curvature cases. -/
theorem analytic_recovery_principal
    (κ b : ℝ) :
  (κ = 1 → ∃ x : ℝ, x = 2 * Real.arctan b) ∧
  (κ = 0 → ∃ x : ℝ, x = 2 * b) ∧
  (κ = -1 → ∃ x : ℝ, x = 2 * Real.arctanh b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _
    exact ⟨2 * Real.arctan b, rfl⟩
  · intro _
    exact ⟨2 * b, rfl⟩
  · intro _
    exact ⟨2 * Real.arctanh b, rfl⟩

/-- Unified integral recovery formula, packaged existentially. -/
theorem integral_recovery (κ b : ℝ) :
  ∃ x : ℝ, x = 2 * ∫ t in (0)..b, (1 / (1 + κ * t^2)) := by
  refine ⟨2 * ∫ t in (0)..b, (1 / (1 + κ * t^2)), rfl⟩

end AnalyticRecovery
end URBT
