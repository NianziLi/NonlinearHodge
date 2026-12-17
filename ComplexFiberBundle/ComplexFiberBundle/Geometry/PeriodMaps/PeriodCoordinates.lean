import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-! # Period coordinates for the rank-one cotangent model -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The order of the real coordinates is ((q_x,q_y),(p_x,p_y)). -/
abbrev Coordinates (W : Type*) := (W × W) × (W × W)

variable (Y : W ≃ₗ[ℝ] W) (X : W →ₗ[ℝ] W)

/-- Formula for J_A with Y equal to the imaginary part of the period matrix. -/
def structureA (v : Coordinates W) : Coordinates W :=
  ((Y v.2.2, Y v.2.1), (-Y.symm v.1.2, -Y.symm v.1.1))

/-- Rotation by i in the q and p coordinates. -/
def structureB (v : Coordinates W) : Coordinates W :=
  ((-v.1.2, v.1.1), (-v.2.2, v.2.1))

theorem structureA_sq (v : Coordinates W) : structureA Y (structureA Y v) = -v := by
  rcases v with ⟨⟨qx,qy⟩,⟨px,py⟩⟩
  simp [structureA]

omit [Module ℝ W] in
theorem structureB_sq (v : Coordinates W) : structureB (structureB v) = -v := by
  rcases v with ⟨⟨qx,qy⟩,⟨px,py⟩⟩
  simp [structureB]

theorem structures_anticommute (v : Coordinates W) :
    structureA Y (structureB v) = -structureB (structureA Y v) := by
  rcases v with ⟨⟨qx,qy⟩,⟨px,py⟩⟩
  simp [structureA, structureB]

/-- The four coordinates are now ((Re ξ, Im ξ),(Re η, Im η)). -/
def period (v : Coordinates W) : Coordinates W :=
  ((Y.symm v.1.2, -v.2.1),
    (v.1.1 - X (Y.symm v.1.2), X v.2.1 - Y v.2.2))

def ofPeriod (v : Coordinates W) : Coordinates W :=
  ((v.2.1 + X v.1.1, Y v.1.1),
    (-v.1.2, Y.symm (-(X v.1.2) - v.2.2)))

theorem period_ofPeriod (v : Coordinates W) : period Y X (ofPeriod Y X v) = v := by
  rcases v with ⟨⟨ξr, ξi⟩,⟨ηr, ηi⟩⟩
  simp [period, ofPeriod]

theorem ofPeriod_period (v : Coordinates W) : ofPeriod Y X (period Y X v) = v := by
  rcases v with ⟨⟨qx,qy⟩,⟨px,py⟩⟩
  simp [period, ofPeriod]

/-- The differential of the period coordinates intertwines J_A with i.
These coordinate maps are linear, so this is also the coordinate identity. -/
theorem period_complex (v : Coordinates W) :
    period Y X (structureA Y v) = structureB (period Y X v) := by
  rcases v with ⟨⟨qx,qy⟩,⟨px,py⟩⟩
  simp [period, structureA, structureB, neg_sub, sub_eq_add_neg, add_comm]

/-- Translation by the period lattice becomes translation of the two real
period coordinates by the two lattice vectors. -/
theorem period_translation (v : Coordinates W) (m n : W) :
    period Y X (v + ((m + X n, Y n), (0, 0))) =
      period Y X v + ((n, 0), (m, 0)) := by
  rcases v with ⟨⟨qx,qy⟩,⟨px,py⟩⟩
  simp [period, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

end NonlinearHodge.PaperGeometry.PeriodCoordinates
