import Mathlib
namespace URBTVerified
noncomputable section
structure KNum (κ : ℝ) where
  re : ℝ
  im : ℝ
def mul {κ : ℝ} (z w : KNum κ) : KNum κ :=
  ⟨z.re * w.re - κ * z.im * w.im, z.re * w.im + z.im * w.re⟩
def norm {κ : ℝ} (z : KNum κ) : ℝ := z.re^2 + κ*z.im^2
def conj {κ : ℝ} (z : KNum κ) : KNum κ := ⟨z.re, -z.im⟩
theorem norm_mul {κ : ℝ} (z w : KNum κ) :
    norm (mul z w) = norm z * norm w := by
  simp [norm, mul]
  ring
theorem mul_assoc {κ : ℝ} (a b c : KNum κ) :
    mul (mul a b) c = mul a (mul b c) := by
  have hre : (mul (mul a b) c).re = (mul a (mul b c)).re := by
    simp [mul]; ring
  have him : (mul (mul a b) c).im = (mul a (mul b c)).im := by
    simp [mul]; ring
  cases a; cases b; cases c
  simp_all [mul]
theorem bend_norm (κ b : ℝ) (h : 1 + κ*b^2 ≠ 0) :
    norm (⟨(1 - κ*b^2)/(1 + κ*b^2), 2*b/(1 + κ*b^2)⟩ : KNum κ) = 1 := by
  simp [norm]
  field_simp
  ring
theorem bend_chart (κ b : ℝ) (h : 1 + κ*b^2 ≠ 0) :
    (2*b/(1 + κ*b^2))/(1+(1 - κ*b^2)/(1 + κ*b^2)) = b := by
  have hd : 1+(1 - κ*b^2)/(1 + κ*b^2) = 2/(1 + κ*b^2) := by
    field_simp
    ring
  rw [hd]
  have hn : 1 + b ^ 2 * κ ≠ 0 := by simpa [mul_comm] using h
  field_simp [hn]
end
end URBTVerified
#print axioms URBTVerified.norm_mul
#print axioms URBTVerified.mul_assoc
#print axioms URBTVerified.bend_norm
#print axioms URBTVerified.bend_chart
