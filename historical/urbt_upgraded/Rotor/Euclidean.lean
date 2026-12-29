import Rotor.Core
import Rotor.Vec2
import Rotor.Bend
import Mathlib.Tactic

namespace URBT
open Vec2

namespace Euclidean

/-- Relative rotor from one unit vector to another in the Euclidean/circular case. -/
def relRotorUnit (u v : Vec2.UnitVec2) : Rotor 1 :=
  ⟨
    ⟨Vec2.dot u.v v.v, Vec2.det u.v v.v⟩,
    by
      have hu : Vec2.normSq u.v = 1 := u.normSq_eq
      have hv : Vec2.normSq v.v = 1 := v.normSq_eq
      have hL := Vec2.lagrange u.v v.v
      simp [Vec2.normSq, hu, hv] at hL ⊢
      exact hL
  ⟩

@[simp] theorem relRotorUnit_re (u v : Vec2.UnitVec2) :
    (relRotorUnit u v).1.re = Vec2.dot u.v v.v := rfl

@[simp] theorem relRotorUnit_im (u v : Vec2.UnitVec2) :
    (relRotorUnit u v).1.im = Vec2.det u.v v.v := rfl

/-- Relative bend from one unit vector to another. -/
def relBendUnit (u v : Vec2.UnitVec2)
    (h : Rotor.NonAntipodal (relRotorUnit u v)) : ℝ :=
  Rotor.bend (relRotorUnit u v) h

@[simp] theorem relBendUnit_formula (u v : Vec2.UnitVec2)
    (h : Rotor.NonAntipodal (relRotorUnit u v)) :
    relBendUnit u v h = Vec2.det u.v v.v / (1 + Vec2.dot u.v v.v) := by
  simp [relBendUnit, Rotor.bend, relRotorUnit]

/-- Ordered composition of relative rotors for unit vectors. -/
theorem relRotorUnit_comp (u v w : Vec2.UnitVec2) :
  relRotorUnit u w = relRotorUnit v w * relRotorUnit u v := by
  ext <;> simp [relRotorUnit, Vec2.dot, Vec2.det, Vec2.normSq, v.normSq_eq] <;> ring

/-- Relative rotor for arbitrary nonzero vectors via normalization. -/
noncomputable def relRotor (u v : Vec2) (hu : Vec2.normSq u ≠ 0) (hv : Vec2.normSq v ≠ 0) : Rotor 1 :=
  relRotorUnit (Vec2.normalize u hu) (Vec2.normalize v hv)

/-- Relative bend for arbitrary nonzero vectors. -/
noncomputable def relBend (u v : Vec2) (hu : Vec2.normSq u ≠ 0) (hv : Vec2.normSq v ≠ 0)
    (h : Rotor.NonAntipodal (relRotor u v hu hv)) : ℝ :=
  Rotor.bend (relRotor u v hu hv) h

/-- Closed-form relative rotor formula after normalization. -/
theorem relRotor_formula (u v : Vec2) (hu : Vec2.normSq u ≠ 0) (hv : Vec2.normSq v ≠ 0) :
  (relRotor u v hu hv).1.re = Vec2.dot u v / (Real.sqrt (Vec2.normSq u) * Real.sqrt (Vec2.normSq v))
  ∧
  (relRotor u v hu hv).1.im = Vec2.det u v / (Real.sqrt (Vec2.normSq u) * Real.sqrt (Vec2.normSq v)) := by
  have hsu : Real.sqrt (Vec2.normSq u) ≠ 0 := Vec2.sqrt_normSq_ne_zero u hu
  have hsv : Real.sqrt (Vec2.normSq v) ≠ 0 := Vec2.sqrt_normSq_ne_zero v hv
  constructor <;>
  · simp [relRotor, relRotorUnit, Vec2.normalize_v, Vec2.dot_smul_smul, Vec2.det_smul_smul,
      div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    field_simp [hsu, hsv]
    ring
  · simp [relRotor, relRotorUnit, Vec2.normalize_v, Vec2.dot_smul_smul, Vec2.det_smul_smul,
      div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    field_simp [hsu, hsv]
    ring

/-- Direct vector formula for relative bend. -/
theorem relBend_formula (u v : Vec2) (hu : Vec2.normSq u ≠ 0) (hv : Vec2.normSq v ≠ 0)
    (h : Rotor.NonAntipodal (relRotor u v hu hv)) :
  relBend u v hu hv h =
    Vec2.det u v /
      (Real.sqrt (Vec2.normSq u) * Real.sqrt (Vec2.normSq v) + Vec2.dot u v) := by
  rcases relRotor_formula u v hu hv with ⟨hre, him⟩
  simp [relBend, Rotor.bend, hre, him, div_eq_mul_inv]
  field_simp [Vec2.sqrt_normSq_ne_zero u hu, Vec2.sqrt_normSq_ne_zero v hv]
  ring

/-- Ordered composition of relative turns for arbitrary nonzero vectors. -/
theorem relRotor_comp (u v w : Vec2)
    (hu : Vec2.normSq u ≠ 0) (hv : Vec2.normSq v ≠ 0) (hw : Vec2.normSq w ≠ 0) :
  relRotor u w hu hw = relRotor v w hv hw * relRotor u v hu hv := by
  simpa [relRotor] using relRotorUnit_comp (Vec2.normalize u hu) (Vec2.normalize v hv) (Vec2.normalize w hw)

end Euclidean
end URBT
