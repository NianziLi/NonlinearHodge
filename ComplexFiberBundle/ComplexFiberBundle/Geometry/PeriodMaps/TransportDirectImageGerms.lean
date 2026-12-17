import ComplexFiberBundle.Geometry.PeriodMaps.StructureBaseChange

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ContDiff Manifold TensorProduct
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Submersion

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open MovingData LocalSheaf

namespace FamilyTransport

variable {X Y S A : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
    {f : X → S} {h : Y → S} (p : Products f) (r : Products h) [CommRing A]
    {P : ∀ s : S, Germ (𝓝 s) A → Prop} {M : S → Type} [∀ s, CommRing (M s)]
    (hp : ∀ s, BaseGermsLocal s P) (G : ∀ s, GermCoordinates s P (M s))
    (hm : RingCoordinates G) (j : Y ≃ₜ X) (hj : ∀ y, f (j y) = h y)

theorem idPull (P : ∀ s : S, Germ (𝓝 s) A → Prop) :
    PullsBaseGerms P P id (AddMonoidHom.id A) := fun _ _ hv => hv

omit [TopologicalSpace S] in
include hj in
theorem inverse_over (x : X) : h (j.symm x) = f x :=
  (hj (j.symm x)).symm.trans (congrArg f (j.apply_symm_apply x))

/-- A change of total space over the identity transports cohomology germs. -/
def germ (s : S) : ROne p hp G s → ROne r hp G s :=
  liftGerm p.cont G G (AddMonoidHom.id A) r.cont j.continuous continuous_id
    hj (idPull P) s

include hm in
theorem germ_mix (s : S) (m n : M s) (x y : ROne p hp G s) :
    germ p r hp G j hj s (m • x + n • y) =
      m • germ p r hp G j hj s x + n • germ p r hp G j hj s y := by
  obtain ⟨U,hs,a,d,ha,hd,u,v,w,ea,ed,hx,hy,hz,e⟩ :=
    (mixed_actual p hp G hm s m n x y _).mpr rfl
  apply (mixed_actual r hp G hm s m n _ _ _).mp
  let l := liftCode p.cont G G (AddMonoidHom.id A) r.cont j.continuous
    continuous_id hj (idPull P) (V := U)
  refine ⟨U,hs,a,d,ha,hd,l u,l v,l w,ea,ed,congrArg (germ p r hp G j hj s) hx,
    congrArg (germ p r hp G j hj s) hy,congrArg (germ p r hp G j hj s) hz,?_⟩
  intro i
  funext z
  change w.rep (j i) (j z) = a (h z) * u.rep (j i) (j z) + d (h z) * v.rep (j i) (j z)
  rw [e]
  simp only [mixFn,hj]

theorem germ_inverse (s : S) (x : ROne p hp G s) :
    germ r p hp G j.symm (inverse_over j hj) s (germ p r hp G j hj s x) = x := by
  refine Quot.inductionOn x ?_
  rintro ⟨U,hs,b⟩
  refine Quot.inductionOn b ?_
  intro u
  let v := liftCode p.cont G G (AddMonoidHom.id A) r.cont j.continuous
    continuous_id hj (idPull P) u
  let w := liftCode r.cont G G (AddMonoidHom.id A) p.cont j.symm.continuous
    continuous_id (inverse_over j hj) (idPull P) v
  change openGerm p.cont _ U (clQ w) hs = openGerm p.cont _ U (clQ u) hs
  have he : w.rep = u.rep := by
    funext a b
    change u.rep (j (j.symm a)) (j (j.symm b)) = u.rep a b
    rw [j.apply_symm_apply,j.apply_symm_apply]
  have hw : w = u := by
    generalize w = c at he ⊢
    cases c
    cases u
    cases he
    rfl
  rw [hw]

def equiv (s : S) : ROne p hp G s ≃ₗ[M s] ROne r hp G s where
  toFun := germ p r hp G j hj s
  invFun := germ r p hp G j.symm (inverse_over j hj) s
  left_inv := germ_inverse p r hp G j hj s
  right_inv := germ_inverse r p hp G j.symm (inverse_over j hj) s
  map_add' x y := by
    simpa only [one_smul] using germ_mix p r hp G hm j hj s 1 1 x y
  map_smul' m x := by
    simpa only [zero_smul,add_zero,RingHom.id_apply] using germ_mix p r hp G hm j hj s m 0 x x

theorem regular (s : S) (x : ∀ t, ROne p hp G t) (hx : imageReg p hp G s x) :
    imageReg r hp G s (fun t => germ p r hp G j hj t (x t)) :=
  image_lift p hp G r hp G j.continuous continuous_id hj (AddMonoidHom.id A)
    (idPull P) s x ⟨x,hx,Eventually.of_forall fun _ => rfl⟩

theorem criterion (s : S) (x : ∀ t, ROne p hp G t) :
    imageReg p hp G s x ↔ imageReg r hp G s (fun t => equiv p r hp G hm j hj t (x t)) := by
  refine ⟨regular p r hp G j hj s x,fun hx => ?_⟩
  apply (good_image p hp G).congr _ (regular r p hp G j.symm (inverse_over j hj) s _ hx)
  exact Eventually.of_forall fun t => germ_inverse p r hp G j hj t (x t)

end FamilyTransport

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
