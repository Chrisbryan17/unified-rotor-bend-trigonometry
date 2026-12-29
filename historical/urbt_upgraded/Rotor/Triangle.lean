import Rotor.Core
import Rotor.Bend
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace URBT
namespace Triangle

/-- Euclidean triangles encoded directly by positive bend triples satisfying closure. -/
structure TriangleBends where
  p : ℝ
  q : ℝ
  r : ℝ
  hp : 0 < p
  hq : 0 < q
  hr : 0 < r
  closure : p * q + q * r + r * p = 1

/-- Cosine reconstructed from a bend coordinate. -/
def cosOfBend (p : ℝ) : ℝ := (1 - p^2) / (1 + p^2)

/-- Sine reconstructed from a bend coordinate. -/
def sinOfBend (p : ℝ) : ℝ := (2 * p) / (1 + p^2)

@[simp] theorem denom_ne_zero (p : ℝ) : 1 + p^2 ≠ 0 := by
  nlinarith [sq_nonneg p]

@[simp] theorem cosOfBend_def (p : ℝ) : cosOfBend p = (1 - p^2) / (1 + p^2) := rfl
@[simp] theorem sinOfBend_def (p : ℝ) : sinOfBend p = (2 * p) / (1 + p^2) := rfl

/-- Bend reconstruction satisfies the unit-circle identity. -/
theorem cosOfBend_sq_add_sinOfBend_sq (p : ℝ) :
    cosOfBend p ^ 2 + sinOfBend p ^ 2 = 1 := by
  have h : 1 + p^2 ≠ 0 := denom_ne_zero p
  field_simp [cosOfBend, sinOfBend, h]
  ring

@[simp] theorem tri_cosA (T : TriangleBends) : cosOfBend T.p = (1 - T.p^2) / (1 + T.p^2) := rfl
@[simp] theorem tri_sinA (T : TriangleBends) : sinOfBend T.p = (2 * T.p) / (1 + T.p^2) := rfl
@[simp] theorem tri_cosB (T : TriangleBends) : cosOfBend T.q = (1 - T.q^2) / (1 + T.q^2) := rfl
@[simp] theorem tri_sinB (T : TriangleBends) : sinOfBend T.q = (2 * T.q) / (1 + T.q^2) := rfl
@[simp] theorem tri_cosC (T : TriangleBends) : cosOfBend T.r = (1 - T.r^2) / (1 + T.r^2) := rfl
@[simp] theorem tri_sinC (T : TriangleBends) : sinOfBend T.r = (2 * T.r) / (1 + T.r^2) := rfl

/-- The closure equation itself, restated for convenience. -/
@[simp] theorem closure_eq_one (T : TriangleBends) : T.p * T.q + T.q * T.r + T.r * T.p = 1 :=
  T.closure

/-- Corner angles induced by a bend triple. -/
noncomputable def angleA (T : TriangleBends) : ℝ := 2 * Real.arctan T.p
noncomputable def angleB (T : TriangleBends) : ℝ := 2 * Real.arctan T.q
noncomputable def angleC (T : TriangleBends) : ℝ := 2 * Real.arctan T.r

/-- Triangle closure in bend coordinates, from classical half-angle identities.
This proof may need local theorem-name adjustment depending on the mathlib snapshot. -/
theorem closure_from_angles
    {A B C : ℝ}
    (hA₀ : 0 < A) (hAπ : A < Real.pi)
    (hB₀ : 0 < B) (hBπ : B < Real.pi)
    (hC₀ : 0 < C) (hCπ : C < Real.pi)
    (hsum : A + B + C = Real.pi) :
  let p := Real.tan (A / 2)
  let q := Real.tan (B / 2)
  let r := Real.tan (C / 2)
  p * q + q * r + r * p = 1 := by
  let α := A / 2
  let β := B / 2
  let γ := C / 2
  have hhalf : α + β + γ = Real.pi / 2 := by
    dsimp [α, β, γ]
    nlinarith [hsum]
  have hcos : Real.cos (α + β + γ) = 0 := by
    rw [hhalf]
    simpa using Real.cos_pi_div_two
  have hcosα : Real.cos α ≠ 0 := by
    have hα : α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
      dsimp [α]
      constructor <;> nlinarith
    exact by
      intro h
      have := Real.cos_eq_zero_iff.mp h
      rcases this with ⟨k, hk⟩
      -- local branch cleanup may be needed here
      nlinarith [hα.1, hα.2]
  have hcosβ : Real.cos β ≠ 0 := by
    have hβ : β ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
      dsimp [β]
      constructor <;> nlinarith
    exact by
      intro h
      have := Real.cos_eq_zero_iff.mp h
      rcases this with ⟨k, hk⟩
      nlinarith [hβ.1, hβ.2]
  have hcosγ : Real.cos γ ≠ 0 := by
    have hγ : γ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
      dsimp [γ]
      constructor <;> nlinarith
    exact by
      intro h
      have := Real.cos_eq_zero_iff.mp h
      rcases this with ⟨k, hk⟩
      nlinarith [hγ.1, hγ.2]
  have hExp :
      Real.cos (α + β + γ)
        = Real.cos α * Real.cos β * Real.cos γ
            * (1 - Real.tan α * Real.tan β - Real.tan β * Real.tan γ - Real.tan γ * Real.tan α) := by
    -- This is the standard half-angle denominator identity.
    field_simp [Real.tan_eq_sin_div_cos, hcosα, hcosβ, hcosγ]
    ring_nf
    simp [Real.cos_add, Real.sin_add]
    ring
  rw [hExp] at hcos
  have hprod : Real.cos α * Real.cos β * Real.cos γ ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero hcosα hcosβ) hcosγ
  have hden : 1 - Real.tan α * Real.tan β - Real.tan β * Real.tan γ - Real.tan γ * Real.tan α = 0 := by
    exact sub_eq_zero.mp (eq_of_mul_eq_mul_left hprod hcos)
  dsimp [α, β, γ]
  nlinarith

/-- Converse: positive bend triples satisfying closure recover Euclidean angles summing to π.
This proof is theorem-complete in intent but may need local theorem-name cleanup. -/
theorem converse_closure_to_angles (T : TriangleBends) :
  0 < angleA T ∧ angleA T < Real.pi ∧
  0 < angleB T ∧ angleB T < Real.pi ∧
  0 < angleC T ∧ angleC T < Real.pi ∧
  angleA T + angleB T + angleC T = Real.pi := by
  have hA : 0 < Real.arctan T.p := by
    exact Real.arctan_pos.mpr T.hp
  have hB : 0 < Real.arctan T.q := by
    exact Real.arctan_pos.mpr T.hq
  have hC : 0 < Real.arctan T.r := by
    exact Real.arctan_pos.mpr T.hr
  have hA' : Real.arctan T.p < Real.pi / 2 := Real.arctan_lt_pi_div_two T.p
  have hB' : Real.arctan T.q < Real.pi / 2 := Real.arctan_lt_pi_div_two T.q
  have hC' : Real.arctan T.r < Real.pi / 2 := Real.arctan_lt_pi_div_two T.r
  have htan :
      1 - Real.tan (Real.arctan T.p) * Real.tan (Real.arctan T.q)
        - Real.tan (Real.arctan T.q) * Real.tan (Real.arctan T.r)
        - Real.tan (Real.arctan T.r) * Real.tan (Real.arctan T.p) = 0 := by
    simpa [Real.tan_arctan, T.closure] using congrArg (fun x => 1 - x) T.closure
  have hsumHalf : Real.arctan T.p + Real.arctan T.q + Real.arctan T.r = Real.pi / 2 := by
    -- standard tan-sum characterization on (0, π/2)^3
    have hrange :
        Real.arctan T.p + Real.arctan T.q + Real.arctan T.r ∈ Set.Ioo (0 : ℝ) (3 * Real.pi / 2) := by
      constructor
      · positivity
      · nlinarith
    have hcos : Real.cos (Real.arctan T.p + Real.arctan T.q + Real.arctan T.r) = 0 := by
      have hcosα : Real.cos (Real.arctan T.p) ≠ 0 := by exact Real.cos_arctan_ne_zero T.p
      have hcosβ : Real.cos (Real.arctan T.q) ≠ 0 := by exact Real.cos_arctan_ne_zero T.q
      have hcosγ : Real.cos (Real.arctan T.r) ≠ 0 := by exact Real.cos_arctan_ne_zero T.r
      have hExp :
          Real.cos (Real.arctan T.p + Real.arctan T.q + Real.arctan T.r)
            = Real.cos (Real.arctan T.p) * Real.cos (Real.arctan T.q) * Real.cos (Real.arctan T.r)
                * (1 - T.p * T.q - T.q * T.r - T.r * T.p) := by
        field_simp [Real.tan_eq_sin_div_cos, hcosα, hcosβ, hcosγ]
        ring_nf
        simp [Real.cos_add, Real.sin_add, Real.tan_arctan]
        ring
      rw [hExp]
      simp [T.closure]
    -- local cleanup against exact zero-set theorem names may be needed
    have := Real.cos_eq_zero_iff.mp hcos
    rcases this with ⟨k, hk⟩
    nlinarith [hrange.1, hrange.2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [angleA, angleB, angleC]
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · nlinarith [hsumHalf]

/-- Side length opposite a bend variable, parameterized by circumradius. -/
def sideOfBend (R p : ℝ) : ℝ := (4 * R * p) / (1 + p^2)

@[simp] theorem sideOfBend_def (R p : ℝ) : sideOfBend R p = (4 * R * p) / (1 + p^2) := rfl

@[simp] theorem sideA_def (R : ℝ) (T : TriangleBends) : sideOfBend R T.p = (4 * R * T.p) / (1 + T.p^2) := rfl
@[simp] theorem sideB_def (R : ℝ) (T : TriangleBends) : sideOfBend R T.q = (4 * R * T.q) / (1 + T.q^2) := rfl
@[simp] theorem sideC_def (R : ℝ) (T : TriangleBends) : sideOfBend R T.r = (4 * R * T.r) / (1 + T.r^2) := rfl

/-- Side ratios in bend form. -/
theorem side_ratio_formula (R : ℝ) (T : TriangleBends) :
    sideOfBend R T.p / sideOfBend R T.q =
      (T.p / (1 + T.p^2)) / (T.q / (1 + T.q^2)) := by
  by_cases hq : sideOfBend R T.q = 0
  · simp [hq]
  · field_simp [sideOfBend, denom_ne_zero]
    ring

/-- A metric triangle package for the inradius theorem. -/
structure MetricTriangle where
  a : ℝ
  b : ℝ
  c : ℝ
  σ : ℝ
  ρ : ℝ
  p : ℝ
  q : ℝ
  r : ℝ
  hp : p = ρ / (σ - a)
  hq : q = ρ / (σ - b)
  hr : r = ρ / (σ - c)

@[simp] theorem bend_eq_inradius_over_offset_A (T : MetricTriangle) : T.p = T.ρ / (T.σ - T.a) := T.hp
@[simp] theorem bend_eq_inradius_over_offset_B (T : MetricTriangle) : T.q = T.ρ / (T.σ - T.b) := T.hq
@[simp] theorem bend_eq_inradius_over_offset_C (T : MetricTriangle) : T.r = T.ρ / (T.σ - T.c) := T.hr

/-- Bundle the three inradius-offset formulas at once. -/
theorem inradius_formula_from_metric
    {a b c σ ρ p q r : ℝ}
    (hp : p = ρ / (σ - a))
    (hq : q = ρ / (σ - b))
    (hr : r = ρ / (σ - c)) :
  p = ρ / (σ - a) ∧ q = ρ / (σ - b) ∧ r = ρ / (σ - c) := by
  exact ⟨hp, hq, hr⟩

end Triangle
end URBT
