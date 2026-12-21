import NonlinearBKNMorphism.Geometry.DolbeaultOperators.GlobalDolbeault
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultExtension

/-! # The signed realization of a global Dolbeault class in sheaf cohomology

For the paper's total differential δ + (−1)^p ∂̄, the global form r corresponds
to the connecting class of −r in the short analytic resolution. Its local
primitives σᵢ − ∇ have Čech difference σⱼ − σᵢ. A global exact form gives a
global lift, so the signed connecting map factors through global Dolbeault H¹.
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace
namespace NonlinearHodge.PaperGeometry.SignedDolbeaultClass
open SheafComparison CoverDolbeault

universe u e
variable {X : Type u} [TopologicalSpace X]
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

/-- Evaluating at the free global generator makes the section equivalence additive. -/
def sectionAddEquiv (F : AbSheaf.{u,u} X) :
    (IntegerSheaf X ⟶ F) ≃+ Sections F where
  toEquiv := sectionEquiv F
  map_add' f g := by
    let one := sectionEquiv (IntegerSheaf X) (𝟙 _)
    have eval (t : IntegerSheaf X ⟶ F) : sectionEquiv F t = t.hom.app (op ⊤) one := by
      simpa only [Category.id_comp] using sectionEquiv_naturality (𝟙 _) t
    change sectionEquiv F (f + g) = sectionEquiv F f + sectionEquiv F g
    rw [eval (f + g), eval f, eval g]
    rfl

variable [HasExt.{e} (AbSheaf.{u,u} X)]
  {S : ShortComplex (AbSheaf.{u,u} X)}

/-- The additive connecting homomorphism on global sections. -/
def boundaryHom (hS : S.ShortExact) : Sections S.X₃ →+ Sheaf.H.{e} S.X₁ 1 where
  toFun := boundaryOfSection hS
  map_zero' := by
    change (Ext.mk₀ ((sectionAddEquiv S.X₃).symm 0)).comp hS.extClass _ = 0
    rw [map_zero, Ext.mk₀_zero, Ext.zero_comp]
  map_add' a b := by
    change (Ext.mk₀ ((sectionAddEquiv S.X₃).symm (a + b))).comp hS.extClass _ = _
    rw [map_add, Ext.mk₀_add, Ext.add_comp]
    rfl

variable {F G H : X → Type*}
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
  [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]
  {P : Forms F} {Q : Forms G} {T : Forms H}
  (D : DolbeaultData P Q T)

/-- Evaluation in the chosen analytic resolution. The comparison involves only
sections in degrees zero and one and the differential on global sections. -/
structure SectionMaps (A : ShortComplex (AbSheaf.{u,u} X)) where
  closed : GlobalDolbeault.Closed D →+ Sections A.X₃
  smooth : Section P ⊤ → Sections A.X₂
  dbar_compat (t : Section P ⊤) :
    A.g.hom.app (op ⊤) (smooth t) = closed (GlobalDolbeault.boundary D t)

/-- Exactly lifted sections map to zero in genuine sheaf H¹. -/
theorem kills_boundary (hS : S.ShortExact) (m : SectionMaps D S)
    (t : Section P ⊤) : boundaryHom.{u,e} hS (m.closed (GlobalDolbeault.boundary D t)) = 0 :=
  (boundary_eq_zero_iff_lift_section hS _).2 ⟨m.smooth t, m.dbar_compat t⟩

private theorem signed_map_respects_exacts {Y Z : Type*} [AddCommGroup Y] [AddCommGroup Z]
    (m : GlobalDolbeault.Closed D →+ Y) (δ : Y →+ Z)
    (vanish : ∀ t, δ (m (GlobalDolbeault.boundary D t)) = 0)
    (a b : GlobalDolbeault.Closed D) (h : (GlobalDolbeault.modExacts D).r a b) :
    δ (-(m a)) = δ (-(m b)) := by
  obtain ⟨t, ht⟩ := h
  have eq : GlobalDolbeault.boundary D t = b - a := Subtype.ext ht
  let φ := δ.comp m
  have k : φ (b - a) = 0 := (congrArg φ eq.symm).trans (vanish t)
  have same : φ b = φ a := sub_eq_zero.mp ((φ.map_sub b a).symm.trans k)
  exact (δ.map_neg (m a)).trans ((congrArg Neg.neg same.symm).trans (δ.map_neg (m b)).symm)

/-- The signed comparison with sheaf H¹, defined on the quotient by global exact forms. -/
def realization (hS : S.ShortExact) (m : SectionMaps D S) :
    GlobalDolbeault.H1 D → Sheaf.H.{e} S.X₁ 1 :=
  Quotient.lift (s := GlobalDolbeault.modExacts D)
    (fun r => boundaryHom.{u,e} hS (-(m.closed r)))
    (signed_map_respects_exacts D m.closed (boundaryHom.{u,e} hS) (kills_boundary.{u,e} D hS m))

@[simp] theorem realization_classOf (hS : S.ShortExact) (m : SectionMaps D S)
    (r : GlobalDolbeault.Closed D) :
    realization.{u,e} D hS m (GlobalDolbeault.classOf D r) =
      boundaryOfSection hS (-(m.closed r)) := rfl

end NonlinearHodge.PaperGeometry.SignedDolbeaultClass
