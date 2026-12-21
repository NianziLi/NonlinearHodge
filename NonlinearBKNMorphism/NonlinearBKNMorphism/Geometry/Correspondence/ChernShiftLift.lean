import NonlinearBKNMorphism.Geometry.Correspondence.ChernShiftCoefficient
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.FiberwiseHarmonicMetric

/-!
# The Chern lift of the unshifted Higgs structure

Start with a flat holomorphic bundle and an applicable unitary atlas.
The unshifted Chern lift is characterized by its Dolbeault part
and its real infinitesimal isometry coefficients in every unitary chart.
The shift gives a Chern lift for the original flat structure.
-/

noncomputable section

open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.Fiberwise
open scoped Manifold Topology ContDiff

namespace NonlinearBKNMorphism.HarmonicMetric.ChernShift.Fiber

universe u

variable {S X Y : ComplexManifold.{u}} {F : FlatBundle S X Y}
  {m : ModelForm Y} {g : FiberForm F}
  {a : UnitaryAtlas F m g} {b U : Coefficient S X}

/-- Chern condition before adding the metric conjugate of the Higgs field. -/
def IsHiggsChern (a : UnitaryAtlas F m g) (b U : Coefficient S X) : Prop :=
  (∀ x v, dProj F x (U x v) = v) ∧
  (∀ x v, Simpson.part01 (fun w => U x w) v = dolbeaultCorrection b x v) ∧
  ∀ t ∈ a.frames, isKForm a t (frameCoefficient F t U)

/-- The unitary real coefficient before the shift. -/
def unshifted (F : FlatBundle S X Y) (b : Coefficient S X) : Coefficient S X :=
  let _ : NormedSpace ℝ S.model := realModel S
  let _ : NormedSpace ℝ X.model := realModel X
  fun x => chernLift F b x + rotate b x

theorem unshifted_apply (F : FlatBundle S X Y) (b : Coefficient S X)
    (x : X.carrier) (v : S.model) :
    unshifted F b x v = F.horizontal x v - Complex.I • b x v := by
  change chernLift F b x v + b x (Complex.I • v) = _
  rw [chernLift_apply]
  abel

theorem unshifted_chern (hb : projects a b) : IsHiggsChern a b (unshifted F b) := by
  refine ⟨?_,?_,?_⟩
  · intro x v
    have hs : dProj F x (F.horizontal x v) = v := F.splitting x v
    rw [unshifted_apply,map_sub,hs,map_smul,projects_vertical a hb,smul_zero,sub_zero]
  · intro x v
    unfold Simpson.part01 dolbeaultCorrection conjugateTheta
    simp only [unshifted_apply,map_smul,neg_neg,one_div]
    rw [smul_sub Complex.I,smul_smul,Complex.I_mul_I,neg_one_smul,
      smul_smul,Complex.I_mul_I,neg_one_smul]
    congr 1
    abel
  · intro t ht
    refine isKForm.congr (hb t ht).2 ?_
    intro s _ v
    funext x
    change F.horizontal x.val v - frameLift F t s v x - Complex.I • b x.val v =
      unshifted F b x.val v - frameLift F t s v x
    rw [unshifted_apply]
    abel

/-- Subtract the real part of the Higgs contribution. -/
def shift (U b : Coefficient S X) : Coefficient S X :=
  let _ : NormedSpace ℝ S.model := realModel S
  let _ : NormedSpace ℝ X.model := realModel X
  fun x => U x - rotate b x

theorem shift_apply (U b : Coefficient S X) (x : X.carrier) (v : S.model) :
    shift U b x v = U x v - b x (Complex.I • v) := rfl

theorem shift_chern (hb : projects a b) (hu : IsHiggsChern a b U) :
    IsChern a (shift U b) := by
  let _ : NormedSpace ℝ S.model := realModel S
  let _ : NormedSpace ℝ X.model := realModel X
  refine ⟨?_,?_,?_⟩
  · intro x v
    rw [shift_apply,map_sub,hu.1,projects_vertical a hb,sub_zero]
  · intro x v
    have he := hu.2.1 x v
    unfold Simpson.part01 dolbeaultCorrection conjugateTheta at he
    rw [neg_neg,one_div] at he
    have hd := congrArg (fun z => (2 : ℂ) • z) he
    simp only [smul_smul,mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0),one_smul] at hd
    have hi := congrArg (fun z => Complex.I • z) hd
    simp only [smul_sub,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add] at hi
    rw [map_smul,shift_apply,shift_apply,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,
      smul_sub,smul_sub]
    rw [show U x (Complex.I • v) =
      Complex.I • U x v - (Complex.I • b x (Complex.I • v) + b x v) from by
        rw [← hi]; abel]
    abel
  · intro t ht
    refine isKForm.congr ((hu.2.2 t ht).sub (hb t ht).1.rotated) ?_
    intro s _ v
    funext x
    change U x.val v - frameLift F t s v x - b x.val (Complex.I • v) =
      shift U b x.val v - frameLift F t s v x
    rw [shift_apply]
    abel

theorem unshifted_unique (hb : projects a b) (hu : IsHiggsChern a b U) :
    U = unshifted F b := by
  let _ : NormedSpace ℝ S.model := realModel S
  let _ : NormedSpace ℝ X.model := realModel X
  have he := chern_unique a (shift_chern hb hu) (projects_chern a hb)
  funext x
  apply ContinuousLinearMap.ext
  intro v
  change U x v = chernLift F b x v + b x (Complex.I • v)
  rw [← he,shift_apply,sub_add_cancel]

theorem existsUnique_higgs_chern (hb : projects a b) :
    ∃! U, IsHiggsChern a b U :=
  ⟨unshifted F b,unshifted_chern hb,fun _ => unshifted_unique hb⟩

end NonlinearBKNMorphism.HarmonicMetric.ChernShift.Fiber
