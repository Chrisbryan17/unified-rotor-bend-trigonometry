import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace URBT

/-- The ambient 2-dimensional curvature algebra with formal relation ε² = -κ. -/
structure KNum (κ : ℝ) where
  re : ℝ
  im : ℝ
  deriving DecidableEq, Repr

namespace KNum

variable {κ : ℝ}

@[ext] theorem ext {z w : KNum κ} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; cases hre; cases him; rfl

instance : Zero (KNum κ) := ⟨⟨0, 0⟩⟩
instance : One (KNum κ) := ⟨⟨1, 0⟩⟩
instance : Add (KNum κ) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg (KNum κ) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub (KNum κ) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul (KNum κ) := ⟨fun z w => ⟨z.re * w.re - κ * z.im * w.im, z.re * w.im + z.im * w.re⟩⟩

@[simp] theorem zero_re : (0 : KNum κ).re = 0 := rfl
@[simp] theorem zero_im : (0 : KNum κ).im = 0 := rfl
@[simp] theorem one_re : (1 : KNum κ).re = 1 := rfl
@[simp] theorem one_im : (1 : KNum κ).im = 0 := rfl
@[simp] theorem add_re (z w : KNum κ) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : KNum κ) : (z + w).im = z.im + w.im := rfl
@[simp] theorem neg_re (z : KNum κ) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : KNum κ) : (-z).im = -z.im := rfl
@[simp] theorem sub_re (z w : KNum κ) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : KNum κ) : (z - w).im = z.im - w.im := rfl
@[simp] theorem mul_re (z w : KNum κ) : (z * w).re = z.re * w.re - κ * z.im * w.im := rfl
@[simp] theorem mul_im (z w : KNum κ) : (z * w).im = z.re * w.im + z.im * w.re := rfl

/-- Conjugation in the curvature algebra. -/
def conj (z : KNum κ) : KNum κ := ⟨z.re, -z.im⟩

/-- Quadratic norm associated to κ. -/
def norm (z : KNum κ) : ℝ := z.re^2 + κ * z.im^2

@[simp] theorem conj_re (z : KNum κ) : (conj z).re = z.re := rfl
@[simp] theorem conj_im (z : KNum κ) : (conj z).im = -z.im := rfl
@[simp] theorem norm_def (z : KNum κ) : norm z = z.re^2 + κ * z.im^2 := rfl
@[simp] theorem conj_conj (z : KNum κ) : conj (conj z) = z := by
  ext <;> simp [conj]

@[simp] theorem add_assoc (a b c : KNum κ) : (a + b) + c = a + (b + c) := by
  ext <;> simp [add_assoc]

@[simp] theorem add_comm (a b : KNum κ) : a + b = b + a := by
  ext <;> simp [add_comm]

@[simp] theorem add_zero (a : KNum κ) : a + 0 = a := by
  ext <;> simp

@[simp] theorem zero_add (a : KNum κ) : 0 + a = a := by
  ext <;> simp

@[simp] theorem add_left_neg (a : KNum κ) : -a + a = 0 := by
  ext <;> simp

@[simp] theorem mul_assoc (a b c : KNum κ) : (a * b) * c = a * (b * c) := by
  ext <;> simp [mul_re, mul_im] <;> ring

@[simp] theorem mul_comm (a b : KNum κ) : a * b = b * a := by
  ext <;> simp [mul_re, mul_im] <;> ring

@[simp] theorem one_mul (a : KNum κ) : 1 * a = a := by
  ext <;> simp [mul_re, mul_im]

@[simp] theorem mul_one (a : KNum κ) : a * 1 = a := by
  ext <;> simp [mul_re, mul_im]

@[simp] theorem left_distrib (a b c : KNum κ) : a * (b + c) = a * b + a * c := by
  ext <;> simp [mul_re, mul_im] <;> ring

@[simp] theorem right_distrib (a b c : KNum κ) : (a + b) * c = a * c + b * c := by
  ext <;> simp [mul_re, mul_im] <;> ring

@[simp] theorem conj_mul (z w : KNum κ) : conj (z * w) = conj z * conj w := by
  ext <;> simp [conj, mul_re, mul_im] <;> ring

@[simp] theorem mul_conj (z : KNum κ) : z * conj z = ⟨norm z, 0⟩ := by
  ext <;> simp [conj, norm, mul_re, mul_im] <;> ring

@[simp] theorem conj_mul_self (z : KNum κ) : conj z * z = ⟨norm z, 0⟩ := by
  ext <;> simp [conj, norm, mul_re, mul_im] <;> ring

/-- Multiplicativity of the κ-norm. -/
theorem norm_mul (z w : KNum κ) : norm (z * w) = norm z * norm w := by
  simp [norm, mul_re, mul_im]
  ring

/-- Explicit inverse formula in the ambient algebra when the norm is nonzero. -/
def invOfNorm (z : KNum κ) : KNum κ :=
  ⟨(conj z).re / norm z, (conj z).im / norm z⟩

@[simp] theorem invOfNorm_re (z : KNum κ) : (invOfNorm z).re = z.re / norm z := by
  simp [invOfNorm, conj]

@[simp] theorem invOfNorm_im (z : KNum κ) : (invOfNorm z).im = -z.im / norm z := by
  simp [invOfNorm, conj]

/-- Left inverse formula when the norm is nonzero. -/
theorem mul_invOfNorm {z : KNum κ} (hz : norm z ≠ 0) : z * invOfNorm z = 1 := by
  ext <;> simp [invOfNorm, norm, mul_re, mul_im, hz] <;> field_simp [hz] <;> ring

/-- Right inverse formula when the norm is nonzero. -/
theorem invOfNorm_mul {z : KNum κ} (hz : norm z ≠ 0) : invOfNorm z * z = 1 := by
  rw [mul_comm]
  exact mul_invOfNorm hz

end KNum

/-- The κ-rotor group: norm-1 elements of the ambient algebra. -/
def Rotor (κ : ℝ) := { z : KNum κ // KNum.norm z = 1 }

namespace Rotor

variable {κ : ℝ}

@[ext] theorem ext {R S : Rotor κ} (hre : R.1.re = S.1.re) (him : R.1.im = S.1.im) : R = S := by
  apply Subtype.ext
  exact KNum.ext hre him

@[simp] theorem norm_eq (R : Rotor κ) : KNum.norm R.1 = 1 := R.2
@[simp] theorem sq_norm_eq (R : Rotor κ) : R.1.re^2 + κ * R.1.im^2 = 1 := R.2

instance : Coe (Rotor κ) (KNum κ) := ⟨Subtype.val⟩

instance : One (Rotor κ) := ⟨⟨1, by simp [KNum.norm]⟩⟩

instance : Mul (Rotor κ) := ⟨fun R S =>
  ⟨R.1 * S.1, by
    rw [KNum.norm_mul, R.2, S.2]
    ring
  ⟩⟩

instance : Inv (Rotor κ) := ⟨fun R =>
  ⟨KNum.conj R.1, by
    rcases R with ⟨z, hz⟩
    simp [KNum.norm, KNum.conj, hz]
  ⟩⟩

@[simp] theorem one_re : ((1 : Rotor κ) : KNum κ).re = 1 := rfl
@[simp] theorem one_im : ((1 : Rotor κ) : KNum κ).im = 0 := rfl
@[simp] theorem mul_re (R S : Rotor κ) : ((R * S : Rotor κ) : KNum κ).re = R.1.re * S.1.re - κ * R.1.im * S.1.im := rfl
@[simp] theorem mul_im (R S : Rotor κ) : ((R * S : Rotor κ) : KNum κ).im = R.1.re * S.1.im + R.1.im * S.1.re := rfl
@[simp] theorem inv_re (R : Rotor κ) : ((R⁻¹ : Rotor κ) : KNum κ).re = R.1.re := rfl
@[simp] theorem inv_im (R : Rotor κ) : ((R⁻¹ : Rotor κ) : KNum κ).im = -R.1.im := rfl

@[simp] theorem one_mul (R : Rotor κ) : (1 : Rotor κ) * R = R := by
  ext <;> simp [KNum.mul_re, KNum.mul_im]

@[simp] theorem mul_one (R : Rotor κ) : R * (1 : Rotor κ) = R := by
  ext <;> simp [KNum.mul_re, KNum.mul_im]

@[simp] theorem mul_assoc (R S T : Rotor κ) : (R * S) * T = R * (S * T) := by
  ext <;> simp [KNum.mul_re, KNum.mul_im] <;> ring

@[simp] theorem inv_mul (R : Rotor κ) : R⁻¹ * R = 1 := by
  ext <;> simp [KNum.mul_re, KNum.mul_im, R.2] <;> ring

@[simp] theorem mul_inv (R : Rotor κ) : R * R⁻¹ = 1 := by
  rw [KNum.mul_comm]
  exact inv_mul R

instance : Group (Rotor κ) where
  mul := (· * ·)
  mul_assoc := mul_assoc
  one := 1
  one_mul := one_mul
  mul_one := mul_one
  inv := Inv.inv
  mul_left_inv := inv_mul

/-- Non-antipodal rotors are those with real part not equal to -1. -/
def NonAntipodal (R : Rotor κ) : Prop := R.1.re ≠ -1

end Rotor

end URBT
