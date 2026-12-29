import Rotor.Core
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace URBT
namespace KNum

open Matrix

variable {κ : ℝ}

/-- Matrix realization of the curvature algebra. -/
def toMatrix (z : KNum κ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![z.re, -κ * z.im;
    z.im,  z.re]

@[simp] theorem toMatrix_00 (z : KNum κ) : toMatrix z 0 0 = z.re := by simp [toMatrix]
@[simp] theorem toMatrix_01 (z : KNum κ) : toMatrix z 0 1 = -κ * z.im := by simp [toMatrix]
@[simp] theorem toMatrix_10 (z : KNum κ) : toMatrix z 1 0 = z.im := by simp [toMatrix]
@[simp] theorem toMatrix_11 (z : KNum κ) : toMatrix z 1 1 = z.re := by simp [toMatrix]

/-- Compatibility of the matrix model with multiplication. -/
theorem toMatrix_mul (z w : KNum κ) : toMatrix (z * w) = toMatrix z * toMatrix w := by
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [toMatrix, KNum.mul_re, KNum.mul_im] <;> ring

/-- Determinant of the matrix model equals the κ-norm. -/
theorem det_toMatrix (z : KNum κ) : Matrix.det (toMatrix z) = KNum.norm z := by
  simp [toMatrix, KNum.norm]
  ring

end KNum

namespace Rotor

open Matrix

variable {κ : ℝ}

/-- Determinant-1 matrix representation for rotors. -/
theorem det_toMatrix_rotor (R : Rotor κ) : Matrix.det (KNum.toMatrix R.1) = 1 := by
  rw [KNum.det_toMatrix, R.2]

/-- Matrix representation respects rotor multiplication. -/
theorem toMatrix_mul (R S : Rotor κ) :
    KNum.toMatrix ((R * S : Rotor κ) : KNum κ) =
      KNum.toMatrix (R : KNum κ) * KNum.toMatrix (S : KNum κ) := by
  exact KNum.toMatrix_mul R.1 S.1

end Rotor
end URBT
