import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace URBT

/-- Concrete 2D vectors for the first-pass Euclidean formalization. -/
structure Vec2 where
  x : ℝ
  y : ℝ
  deriving DecidableEq, Repr

namespace Vec2

@[ext] theorem ext {u v : Vec2} (hx : u.x = v.x) (hy : u.y = v.y) : u = v := by
  cases u; cases v; cases hx; cases hy; rfl

instance : Zero Vec2 := ⟨⟨0, 0⟩⟩
instance : Add Vec2 := ⟨fun u v => ⟨u.x + v.x, u.y + v.y⟩⟩
instance : Neg Vec2 := ⟨fun u => ⟨-u.x, -u.y⟩⟩
instance : Sub Vec2 := ⟨fun u v => ⟨u.x - v.x, u.y - v.y⟩⟩
instance : SMul ℝ Vec2 := ⟨fun r u => ⟨r * u.x, r * u.y⟩⟩

@[simp] theorem smul_x (r : ℝ) (u : Vec2) : (r • u).x = r * u.x := rfl
@[simp] theorem smul_y (r : ℝ) (u : Vec2) : (r • u).y = r * u.y := rfl

/-- Dot product. -/
def dot (u v : Vec2) : ℝ := u.x * v.x + u.y * v.y

/-- Oriented area / 2D determinant. -/
def det (u v : Vec2) : ℝ := u.x * v.y - u.y * v.x

/-- Squared Euclidean norm. -/
def normSq (u : Vec2) : ℝ := dot u u

@[simp] theorem dot_def (u v : Vec2) : dot u v = u.x * v.x + u.y * v.y := rfl
@[simp] theorem det_def (u v : Vec2) : det u v = u.x * v.y - u.y * v.x := rfl
@[simp] theorem normSq_def (u : Vec2) : normSq u = u.x^2 + u.y^2 := by
  simp [normSq, dot]
  ring

@[simp] theorem dot_comm (u v : Vec2) : dot u v = dot v u := by
  simp [dot]
  ring

@[simp] theorem det_skew (u v : Vec2) : det u v = - det v u := by
  simp [det]
  ring

@[simp] theorem dot_zero (u : Vec2) : dot u 0 = 0 := by simp [dot]
@[simp] theorem zero_dot (u : Vec2) : dot 0 u = 0 := by simp [dot]
@[simp] theorem det_zero (u : Vec2) : det u 0 = 0 := by simp [det]
@[simp] theorem zero_det (u : Vec2) : det 0 u = 0 := by simp [det]
@[simp] theorem dot_self (u : Vec2) : dot u u = normSq u := rfl

@[simp] theorem dot_smul_left (r : ℝ) (u v : Vec2) : dot (r • u) v = r * dot u v := by
  simp [dot]
  ring

@[simp] theorem dot_smul_right (r : ℝ) (u v : Vec2) : dot u (r • v) = r * dot u v := by
  simp [dot]
  ring

@[simp] theorem dot_smul_smul (r s : ℝ) (u v : Vec2) : dot (r • u) (s • v) = r * s * dot u v := by
  simp [dot]
  ring

@[simp] theorem det_smul_left (r : ℝ) (u v : Vec2) : det (r • u) v = r * det u v := by
  simp [det]
  ring

@[simp] theorem det_smul_right (r : ℝ) (u v : Vec2) : det u (r • v) = r * det u v := by
  simp [det]
  ring

@[simp] theorem det_smul_smul (r s : ℝ) (u v : Vec2) : det (r • u) (s • v) = r * s * det u v := by
  simp [det]
  ring

@[simp] theorem normSq_smul (r : ℝ) (u : Vec2) : normSq (r • u) = r^2 * normSq u := by
  simp [normSq, dot]
  ring

@[simp] theorem normSq_nonneg (u : Vec2) : 0 ≤ normSq u := by
  simp [normSq_def]
  nlinarith [sq_nonneg u.x, sq_nonneg u.y]

/-- Two-dimensional Lagrange identity. -/
theorem lagrange (u v : Vec2) : dot u v ^ 2 + det u v ^ 2 = normSq u * normSq v := by
  simp [dot, det, normSq]
  ring

/-- A unit vector in the first-pass concrete model. -/
structure UnitVec2 where
  v : Vec2
  normSq_eq : normSq v = 1

namespace UnitVec2

@[ext] theorem ext {u v : UnitVec2} (h : u.v = v.v) : u = v := by
  cases u; cases v; cases h; simp

@[simp] theorem normSq_eq_one (u : UnitVec2) : normSq u.v = 1 := u.normSq_eq

end UnitVec2

/-- A helper showing the square root of a nonzero squared norm is nonzero. -/
theorem sqrt_normSq_ne_zero (u : Vec2) (hu : normSq u ≠ 0) : Real.sqrt (normSq u) ≠ 0 := by
  apply Real.sqrt_ne_zero.2
  exact hu

/-- Concrete normalization map. -/
noncomputable def normalize (u : Vec2) (hu : normSq u ≠ 0) : UnitVec2 := by
  refine ⟨((Real.sqrt (normSq u))⁻¹ : ℝ) • u, ?_⟩
  have hs : Real.sqrt (normSq u) ≠ 0 := sqrt_normSq_ne_zero u hu
  have hsq : (Real.sqrt (normSq u))^2 = normSq u := by
    rw [sq, Real.sq_sqrt]
    exact normSq_nonneg u
  have hmain : (((Real.sqrt (normSq u))⁻¹ : ℝ)^2) * normSq u = 1 := by
    calc
      (((Real.sqrt (normSq u))⁻¹ : ℝ)^2) * normSq u
          = (((Real.sqrt (normSq u))⁻¹ : ℝ)^2) * (Real.sqrt (normSq u))^2 := by simp [hsq]
      _ = 1 := by
            field_simp [hs]
  simpa [normSq_smul] using hmain

@[simp] theorem normalize_v (u : Vec2) (hu : normSq u ≠ 0) :
    (normalize u hu).v = ((Real.sqrt (normSq u))⁻¹ : ℝ) • u := rfl

end Vec2
end URBT
