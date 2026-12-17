import ComplexFiberBundle.Geometry.Energy.SemisimpleSmoothEnergy

/-! # All three fundamental forms on the vertical tangent

Projection along the real horizontal lift gives convenient extensions to
the ambient tangent. Only their restrictions to fibers are used below.
-/

noncomputable section

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

open RelativeSymplectic

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 3100000

universe u v w

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {x : D.total.carrier} {ι : Type w}

namespace NativeReconstruction

variable (r : NativeReconstruction D x)

local notation "πR" => LinearMap.restrictScalars ℝ (TangentSequence.projection (E := D.total.model)
  (B := S.model) D.projection x)

def verticalPart : D.total.model →ₗ[ℝ] NativeVertical D x :=
  (LinearMap.id - r.gm.val.comp πR).codRestrict (LinearMap.ker πR) (by
    intro v
    change πR (v - r.gm.val (πR v)) = 0
    rw [map_sub,r.gm.property,sub_self])

theorem verticalPart_val (u : NativeVertical D x) : r.verticalPart u.val = u := by
  apply Subtype.ext
  have h : πR u.val = 0 := u.property
  change u.val - r.gm.val (πR u.val) = u.val
  rw [h,map_zero,sub_zero]

def extend (K : NativeVertical D x →ₗ[ℝ] NativeVertical D x) :
    D.total.model →L[ℝ] D.total.model := by
  letI : FiniteDimensional ℝ D.total.model := FiniteDimensional.trans ℝ ℂ _
  let L : D.total.model →ₗ[ℝ] D.total.model :=
    (LinearMap.ker πR).subtype.comp (K.comp r.verticalPart)
  exact L.toContinuousLinearMap

theorem extend_apply (K : NativeVertical D x →ₗ[ℝ] NativeVertical D x) (w : D.total.model) :
    r.extend K w = (K (r.verticalPart w)).val := rfl

end NativeReconstruction

namespace VariationAtlas

variable (a : VariationAtlas.{u,v,w} D ι)

def formAB (x : D.total.carrier) : Form D.total.model :=
  let r := a.descend x
  (a.energyForm x).bilinearComp (r.extend r.B) (r.extend LinearMap.id)

def formB (x : D.total.carrier) : Form D.total.model :=
  let r := a.descend x
  (a.formAB x).bilinearComp (r.extend r.A) (r.extend LinearMap.id)

theorem formAB_apply (x : D.total.carrier) (u v : D.total.model) :
    let r := a.descend x
    a.formAB x u v = r.metric (r.A (r.B (r.verticalPart u))) (r.verticalPart v) := by
  intro r
  exact a.energyForm_vertical (r.B (r.verticalPart u)) (r.verticalPart v)

theorem formAB_vertical (u v : NativeVertical D x) :
    let r := a.descend x
    a.formAB x u.val v.val = r.metric (r.A (r.B u)) v := by
  intro r
  have h := a.formAB_apply x u.val v.val
  dsimp only at h
  rw [NativeReconstruction.verticalPart_val,NativeReconstruction.verticalPart_val] at h
  exact h

theorem formB_apply (x : D.total.carrier) (u v : D.total.model) :
    let r := a.descend x
    a.formB x u v = r.metric (r.B (r.verticalPart u)) (r.verticalPart v) := by
  intro r
  have h := a.formAB_vertical (r.A (r.verticalPart u)) (r.verticalPart v)
  dsimp only at h
  have t := (a.laws x).tangent
  rw [t.anticommute,map_neg,t.A_square,neg_neg] at h
  exact h

theorem formB_vertical (u v : NativeVertical D x) :
    a.formB x u.val v.val = (a.descend x).metric ((a.descend x).B u) v := by
  have h := a.formB_apply x u.val v.val
  dsimp only at h
  rw [NativeReconstruction.verticalPart_val,NativeReconstruction.verticalPart_val] at h
  exact h

theorem formAB_skew (x : D.total.carrier) (u v : D.total.model) :
    a.formAB x u v = -a.formAB x v u :=
  (a.formAB_apply x u v).trans (((a.laws x).tangent.kahler_AB.skew _ _).trans
    (congrArg Neg.neg (a.formAB_apply x v u).symm))

theorem formB_skew (x : D.total.carrier) (u v : D.total.model) :
    a.formB x u v = -a.formB x v u :=
  (a.formB_apply x u v).trans (((a.laws x).tangent.kahler_B.skew _ _).trans
    (congrArg Neg.neg (a.formB_apply x v u).symm))

theorem energyForm_skew (x : D.total.carrier) (u v : D.total.model) :
    a.energyForm x u v = -a.energyForm x v u := by
  obtain ⟨i,hx⟩ := a.covers x
  rw [a.energyForm_eq i hx,LocalVariation.nativeEnergyForm_apply,
    LocalVariation.nativeEnergyForm_apply]
  exact energyLeviTwoForm_skew _ _ _ _ _ _

theorem rotate_B (u v : NativeVertical D x) :
    a.formAB x u.val v.val = a.energyForm x (Complex.I • u.val) v.val := by
  have h := a.energyForm_vertical ((a.descend x).B u) v
  have h' := a.formAB_vertical u v
  have he : ((a.descend x).B u).val = Complex.I • u.val :=
    congrArg Subtype.val ((a.laws x).dolbeault u)
  rw [he] at h
  exact h'.trans h.symm

theorem rotate_A (u v : NativeVertical D x) :
    a.formB x u.val v.val = a.formAB x ((a.descend x).A u).val v.val := by
  change a.formAB x ((a.descend x).A ((a.descend x).verticalPart u.val)).val
    ((a.descend x).verticalPart v.val).val = _
  rw [NativeReconstruction.verticalPart_val,NativeReconstruction.verticalPart_val]

end VariationAtlas

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
