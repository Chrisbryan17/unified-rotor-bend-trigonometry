import Rotor.Core
import Mathlib.Tactic

namespace URBT
namespace Rotor

variable {κ : ℝ}

/-- Bend of a non-antipodal rotor. -/
def bend (R : Rotor κ) (h : NonAntipodal R) : ℝ :=
  R.1.im / (1 + R.1.re)

/-- The canonical rotor attached to a bend coordinate. -/
def rotorOfBend (κ : ℝ) (b : ℝ) (h : 1 + κ * b^2 ≠ 0) : Rotor κ :=
  ⟨
    ⟨(1 - κ * b^2) / (1 + κ * b^2), (2 * b) / (1 + κ * b^2)⟩,
    by
      dsimp [KNum.norm]
      field_simp [h]
      ring
  ⟩

@[simp] theorem rotorOfBend_re (b : ℝ) (h : 1 + κ * b^2 ≠ 0) :
    (rotorOfBend κ b h).1.re = (1 - κ * b^2) / (1 + κ * b^2) := rfl

@[simp] theorem rotorOfBend_im (b : ℝ) (h : 1 + κ * b^2 ≠ 0) :
    (rotorOfBend κ b h).1.im = (2 * b) / (1 + κ * b^2) := rfl

/-- Möbius addition law in bend coordinates. -/
def bendAdd (κ : ℝ) (b₁ b₂ : ℝ) : ℝ :=
  (b₁ + b₂) / (1 - κ * b₁ * b₂)

@[simp] theorem bendAdd_zero (b : ℝ) : bendAdd κ b 0 = b := by
  simp [bendAdd]

@[simp] theorem zero_bendAdd (b : ℝ) : bendAdd κ 0 b = b := by
  simp [bendAdd]

@[simp] theorem bendAdd_neg_self (b : ℝ) : bendAdd κ b (-b) = 0 := by
  by_cases h : 1 + κ * b^2 = 0
  · have : 1 - κ * b * (-b) = 0 := by
      simpa [pow_two, mul_assoc, mul_comm, mul_left_comm, add_comm] using h
    simp [bendAdd, this]
  · field_simp [bendAdd]
    ring

@[simp] theorem rotorOfBend_nonAntipodal (b : ℝ) (h : 1 + κ * b^2 ≠ 0) :
    NonAntipodal (rotorOfBend κ b h) := by
  intro hanti
  have hEq : (1 - κ * b^2) / (1 + κ * b^2) = -1 := hanti
  have htwo : (2 : ℝ) = 0 := by
    field_simp [h] at hEq
    linarith
  linarith

@[simp] theorem bend_rotorOfBend (b : ℝ) (h : 1 + κ * b^2 ≠ 0) :
    bend (rotorOfBend κ b h) (rotorOfBend_nonAntipodal (κ := κ) b h) = b := by
  simp [bend, rotorOfBend]
  field_simp [h]
  ring

/-- Denominator nonvanishing for the bend of a non-antipodal rotor. -/
theorem bend_denom_ne_zero (R : Rotor κ) (hR : NonAntipodal R) :
    1 + κ * (bend R hR)^2 ≠ 0 := by
  have h1 : 1 + R.1.re ≠ 0 := by
    intro hz
    apply hR
    linarith
  intro hz
  have hcalc : (1 + R.1.re)^2 * (1 + κ * (bend R hR)^2) = 2 * (1 + R.1.re) := by
    simp [bend, h1]
    field_simp [h1]
    have hnorm : R.1.re^2 + κ * R.1.im^2 = 1 := R.2
    ring_nf
    nlinarith
  have hzero : 2 * (1 + R.1.re) = 0 := by
    simpa [hz] using hcalc
  have : R.1.re = -1 := by linarith
  exact hR this

/-- Reconstruction formula for the real part from bend. -/
theorem re_eq_of_bend (R : Rotor κ) (hR : NonAntipodal R) :
  R.1.re = (1 - κ * (bend R hR)^2) / (1 + κ * (bend R hR)^2) := by
  have h1 : 1 + R.1.re ≠ 0 := by
    intro hz
    apply hR
    linarith
  have h2 : 1 + κ * (bend R hR)^2 ≠ 0 := bend_denom_ne_zero (κ := κ) R hR
  have hnorm : R.1.re^2 + κ * R.1.im^2 = 1 := R.2
  field_simp [bend, h1, h2]
  nlinarith

/-- Reconstruction formula for the imaginary part from bend. -/
theorem im_eq_of_bend (R : Rotor κ) (hR : NonAntipodal R) :
  R.1.im = (2 * bend R hR) / (1 + κ * (bend R hR)^2) := by
  have h1 : 1 + R.1.re ≠ 0 := by
    intro hz
    apply hR
    linarith
  have h2 : 1 + κ * (bend R hR)^2 ≠ 0 := bend_denom_ne_zero (κ := κ) R hR
  have hnorm : R.1.re^2 + κ * R.1.im^2 = 1 := R.2
  field_simp [bend, h1, h2]
  nlinarith

/-- Coordinate reconstruction from bend. -/
theorem rotorOfBend_bend (R : Rotor κ) (hR : NonAntipodal R) :
  rotorOfBend κ (bend R hR) (bend_denom_ne_zero (κ := κ) R hR) = R := by
  ext
  · simp [re_eq_of_bend (κ := κ) R hR]
  · simp [im_eq_of_bend (κ := κ) R hR]

/-- Product of bend parametrizations is the bend parametrization of Möbius addition. -/
theorem rotorOfBend_mul
    (b₁ b₂ : ℝ)
    (h₁ : 1 + κ * b₁^2 ≠ 0)
    (h₂ : 1 + κ * b₂^2 ≠ 0)
    (h₁₂ : 1 - κ * b₁ * b₂ ≠ 0) :
  rotorOfBend κ b₁ h₁ * rotorOfBend κ b₂ h₂
    = rotorOfBend κ (bendAdd κ b₁ b₂)
        (by
          intro hz
          have hprod : (1 + κ * b₁^2) * (1 + κ * b₂^2) = 0 := by
            field_simp [bendAdd, h₁₂] at hz
            ring_nf at hz ⊢
            nlinarith
          exact Or.elim (mul_eq_zero.mp hprod)
            (fun h => h₁ h)
            (fun h => h₂ h)) := by
  ext <;> simp [rotorOfBend, bendAdd, Rotor.mul_re, Rotor.mul_im] <;> field_simp [h₁, h₂, h₁₂] <;> ring

/-- Bend of a rotor product. -/
theorem bend_mul
    (R S : Rotor κ)
    (hR : NonAntipodal R)
    (hS : NonAntipodal S)
    (hRS : NonAntipodal (R * S)) :
  bend (R * S) hRS = bendAdd κ (bend R hR) (bend S hS) := by
  have hR' := rotorOfBend_bend (κ := κ) R hR
  have hS' := rotorOfBend_bend (κ := κ) S hS
  have hRS' := rotorOfBend_bend (κ := κ) (R * S) hRS
  rw [← hRS', ← hR', ← hS']
  simpa [hRS] using bend_rotorOfBend (κ := κ)
    (bendAdd κ (bend R hR) (bend S hS))
    (by
      intro hz
      have htmp := rotorOfBend_mul (κ := κ)
        (bend R hR) (bend S hS)
        (bend_denom_ne_zero (κ := κ) R hR)
        (bend_denom_ne_zero (κ := κ) S hS)
        (by
          intro hbad
          apply hRS
          have : ((R * S : Rotor κ) : KNum κ).re = -1 := by
            rw [re_eq_of_bend (κ := κ) (R * S) hRS]
            have := hbad
            field_simp [this]
          exact this)
      exact hz)

end Rotor
end URBT
