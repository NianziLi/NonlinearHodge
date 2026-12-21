import NonlinearBKNMorphism.Geometry.Suspension.SuspensionChart
import Mathlib.Topology.Algebra.ConstMulAction

/-! # Relative product charts on the actual diagonal quotient -/

noncomputable section
open Set Topology

namespace NonlinearHodge.PaperGeometry.Suspension

variable {S E Γ Y : Type*} [Group Γ] [MulAction Γ E] [MulAction Γ Y]
  [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace Y]
  [TopologicalSpace Γ] [DiscreteTopology Γ] [ContinuousConstSMul Γ Y]

abbrev Total (Γ E Y : Type*) [Group Γ] [MulAction Γ E] [MulAction Γ Y] :=
  Quotient (MulAction.orbitRel Γ (E × Y))

def quotientMap : E × Y → Total Γ E Y := Quotient.mk _

variable (p : E → S) (invariant : ∀ g : Γ, ∀ a : E, p (g • a) = p a)

def project : Total Γ E Y → S :=
  Quotient.lift (p ∘ Prod.fst) (by
    intro x y h
    obtain ⟨g, hg⟩ := h
    change g • y = x at hg
    rw [← hg]
    exact invariant g y.1)

omit [TopologicalSpace Γ] [DiscreteTopology Γ] [ContinuousConstSMul Γ Y] in
theorem continuous_project (hp : Continuous p) : Continuous (project (Y := Y) p invariant) :=
  (hp.comp continuous_fst).quotient_lift _

/-- An equivariant local trivialization of a regular covering with a deck
group. The first-coordinate condition states that it is over the base. -/
structure DeckChart (O : Set S) where
  product : {a : E // p a ∈ O} ≃ₜ O × Γ
  base : ∀ a, (product a).1.val = p a.val
  equivariant : ∀ g : Γ, ∀ a : {a : E // p a ∈ O},
    (product ⟨g • a.val, (invariant g a.val).symm ▸ a.property⟩).2 = g * (product a).2

variable {O : Set S} (C : DeckChart p invariant O)

abbrev RestrictedSource (p : E → S) (O : Set S) (Y : Type*) := {v : E × Y // p v.1 ∈ O}

local notation "Source" => (RestrictedSource p O Y)
abbrev RestrictedTarget (p : E → S) (invariant : ∀ g : Γ, ∀ a : E, p (g • a) = p a)
    (O : Set S) (Y : Type*) [MulAction Γ Y] :=
  {q : Total Γ E Y // project p invariant q ∈ O}

local notation "Target" => (RestrictedTarget p invariant O Y)

def restrictedQuotient (x : Source) : Target := ⟨quotientMap x.val, x.property⟩

omit [TopologicalSpace Γ] [DiscreteTopology Γ] [ContinuousConstSMul Γ Y] in
theorem isQuotientMap_restricted (hp : Continuous p) (hO : IsOpen O) :
    IsQuotientMap (restrictedQuotient (Y := Y) (O := O) p invariant) := by
  have q : IsQuotientMap (quotientMap (Γ := Γ) (E := E) (Y := Y)) :=
    isQuotientMap_quotient_mk'
  have h := q.restrictPreimage_isOpen ((continuous_project (Y := Y) p invariant hp).isOpen_preimage _ hO)
  exact h

def chartOnRep (x : Source) : O × Y :=
  let a := C.product ⟨x.val.1, x.property⟩
  (a.1, a.2⁻¹ • x.val.2)

theorem continuous_chartOnRep : Continuous (chartOnRep (Y := Y) p invariant C) := by
  let e (x : Source) : SuspensionChart.CoverProduct O Γ Y :=
    (C.product ⟨x.val.1, x.property⟩, x.val.2)
  have he : Continuous e := (C.product.continuous_toFun.comp
    (Continuous.subtype_mk continuous_subtype_val.fst _)).prodMk continuous_subtype_val.snd
  exact SuspensionChart.continuous_localCoordinates.comp he

omit [TopologicalSpace Y] [DiscreteTopology Γ] [ContinuousConstSMul Γ Y] in
theorem chartOnRep_equal (x y : Source)
    (h : restrictedQuotient p invariant x = restrictedQuotient p invariant y) :
    chartOnRep p invariant C x = chartOnRep p invariant C y := by
  have eq : (quotientMap x.val : Total Γ E Y) = quotientMap y.val :=
    congrArg Subtype.val h
  obtain ⟨g, hg⟩ := Quotient.exact eq
  change g • y.val = x.val at hg
  have he : (⟨g • y.val.1, (invariant g y.val.1).symm ▸ y.property⟩ : {a : E // p a ∈ O}) =
      ⟨x.val.1, x.property⟩ := Subtype.ext (congrArg Prod.fst hg)
  have hdeck := C.equivariant g ⟨y.val.1, y.property⟩
  rw [he] at hdeck
  have hbase : (C.product ⟨x.val.1, x.property⟩).1 = (C.product ⟨y.val.1, y.property⟩).1 := by
    apply Subtype.ext
    rw [C.base, C.base]
    change p x.val.1 = p y.val.1
    exact (congrArg p (congrArg Prod.fst hg).symm).trans (invariant g y.val.1)
  have hy : x.val.2 = g • y.val.2 := (congrArg Prod.snd hg).symm
  unfold chartOnRep
  dsimp only []
  rw [hbase, hdeck, hy]
  simp [smul_smul, mul_assoc]

/-- Choose a representative of a point in the restricted quotient.
The coordinate function is independent of this choice. -/
def toProduct (hp : Continuous p) (hO : IsOpen O) (x : Target) : O × Y :=
  chartOnRep p invariant C
    (Classical.choose ((isQuotientMap_restricted (Y := Y) p invariant hp hO).surjective x))

omit [DiscreteTopology Γ] [ContinuousConstSMul Γ Y] in
theorem toProduct_onRep (hp : Continuous p) (hO : IsOpen O) (x : Source) :
    toProduct p invariant C hp hO (restrictedQuotient p invariant x) =
      chartOnRep p invariant C x :=
  chartOnRep_equal p invariant C _ x
    (Classical.choose_spec ((isQuotientMap_restricted (Y := Y) p invariant hp hO).surjective
      (restrictedQuotient p invariant x)))

def fromProduct (z : O × Y) : Target :=
  let a := C.product.symm (z.1, 1)
  restrictedQuotient p invariant ⟨(a.val, z.2), a.property⟩

/-- Actual local homeomorphism of the diagonal quotient over a regular
covering chart, with the inverse given by the identity deck coordinate. -/
def productHomeomorph (hp : Continuous p) (hO : IsOpen O) : Target ≃ₜ O × Y where
  toFun := toProduct p invariant C hp hO
  invFun := fromProduct p invariant C
  right_inv z := by
    unfold fromProduct
    rw [toProduct_onRep]
    simp [chartOnRep]
  left_inv z := by
    obtain ⟨x, rfl⟩ := (isQuotientMap_restricted (Y := Y) p invariant hp hO).surjective z
    rw [toProduct_onRep]
    apply Subtype.ext
    symm
    apply Quotient.sound
    let a := C.product ⟨x.val.1, x.property⟩
    let n := C.product.symm (a.1, 1)
    refine ⟨a.2, Prod.ext ?_ ?_⟩
    · let v : {a : E // p a ∈ O} :=
        ⟨a.2 • n.val, (invariant a.2 n.val).symm ▸ n.property⟩
      have hv : C.product v = a := by
        apply Prod.ext
        · apply Subtype.ext
          rw [C.base]
          change p (a.2 • n.val) = a.1.val
          rw [invariant, ← C.base n]
          rw [show C.product n = (a.1, 1) from C.product.apply_symm_apply _]
        · have hd := C.equivariant a.2 n
          change (C.product v).2 = a.2 * (C.product n).2 at hd
          rw [hd]
          change a.2 * (C.product (C.product.symm (a.1, 1))).2 = _
          simp
      have h := C.product.injective hv
      exact congrArg Subtype.val h
    · change a.2 • (a.2⁻¹ • x.val.2) = _
      rw [smul_smul, mul_inv_cancel, one_smul]
  continuous_toFun := by
    apply (isQuotientMap_restricted (Y := Y) p invariant hp hO).continuous_iff.mpr
    convert continuous_chartOnRep (Y := Y) p invariant C using 1
    funext x
    exact toProduct_onRep p invariant C hp hO x
  continuous_invFun := by
    have h : Continuous (restrictedQuotient (Y := Y) (O := O) p invariant) :=
      (isQuotientMap_restricted (Y := Y) p invariant hp hO).continuous
    apply h.comp
    apply Continuous.subtype_mk
    exact ((C.product.symm.continuous_toFun.comp
      (continuous_fst.prodMk continuous_const)).subtype_val).prodMk continuous_snd


omit [DiscreteTopology Γ] [ContinuousConstSMul Γ Y] in
theorem toProduct_base (hp : Continuous p) (hO : IsOpen O) (x : Target) :
    (toProduct p invariant C hp hO x).1.val = project p invariant x.val := by
  obtain ⟨a, rfl⟩ := (isQuotientMap_restricted (Y := Y) p invariant hp hO).surjective x
  rw [toProduct_onRep]
  exact C.base ⟨a.val.1, a.property⟩

section Transitions

variable {J : Set S} (D : DeckChart p invariant J)

private def identityLift (s : ↥(O ∩ J)) : {a : E // p a ∈ J} :=
  D.product.symm (⟨s.val, s.property.2⟩, 1)

omit [DiscreteTopology Γ] in
private theorem identityLift_base (s : ↥(O ∩ J)) :
    p (identityLift p invariant D s).val = s.val := by
  rw [← D.base]
  exact congrArg (fun a : J × Γ => a.1.val) (D.product.apply_symm_apply _)

private def inOtherChart (s : ↥(O ∩ J)) : {a : E // p a ∈ O} :=
  ⟨(identityLift p invariant D s).val, by rw [identityLift_base p invariant D s]; exact s.property.1⟩

/-- The deck coordinate of the other chart's identity lift. As the deck
group is discrete, this continuous function is locally constant. -/
def deckTransition (s : ↥(O ∩ J)) : Γ := (C.product (inOtherChart p invariant D s)).2

omit [DiscreteTopology Γ] in
theorem continuous_deckTransition : Continuous (deckTransition p invariant C D) := by
  have h : Continuous (fun s : ↥(O ∩ J) => (identityLift p invariant D s).val) :=
    (D.product.symm.continuous_toFun.comp
      ((continuous_subtype_val.subtype_mk _).prodMk continuous_const)).subtype_val
  exact (C.product.continuous_toFun.comp (h.subtype_mk _)).snd

omit [TopologicalSpace Y] [DiscreteTopology Γ] [ContinuousConstSMul Γ Y] in
/-- The chart transition fixes the base and acts on the fiber by the inverse
of the locally constant deck coordinate. -/
theorem chartTransition_fiber (s : ↥(O ∩ J)) (y : Y) :
    chartOnRep p invariant C
      ⟨((identityLift p invariant D s).val, y), (inOtherChart p invariant D s).property⟩ =
      (⟨s.val, s.property.1⟩, (deckTransition p invariant C D s)⁻¹ • y) := by
  apply Prod.ext
  · apply Subtype.ext
    change (C.product (inOtherChart p invariant D s)).1.val = s.val
    rw [C.base]
    exact identityLift_base p invariant D s
  · rfl

end Transitions

section Maps

variable {Z : Type*} [MulAction Γ Z] [TopologicalSpace Z]

/-- An equivariant map induces a continuous map of suspended fibers over
the same base. -/
def mapFiber (g : Y → Z) (eqv : ∀ h : Γ, ∀ y : Y, g (h • y) = h • g y) :
    Total Γ E Y → Total Γ E Z :=
  Quotient.lift (fun x => quotientMap (x.1, g x.2)) (by
    intro x y h
    obtain ⟨a, ha⟩ := h
    change a • y = x at ha
    subst x
    apply Quotient.sound
    exact ⟨a, Prod.ext rfl (eqv a y.2).symm⟩)

omit [TopologicalSpace Γ] [DiscreteTopology Γ] [ContinuousConstSMul Γ Y] in
theorem continuous_mapFiber (g : Y → Z) (eqv : ∀ h : Γ, ∀ y : Y, g (h • y) = h • g y)
    (hg : Continuous g) : Continuous (mapFiber (E := E) g eqv) :=
  (continuous_quotient_mk'.comp (continuous_fst.prodMk (hg.comp continuous_snd))).quotient_lift _

end Maps

end NonlinearHodge.PaperGeometry.Suspension
