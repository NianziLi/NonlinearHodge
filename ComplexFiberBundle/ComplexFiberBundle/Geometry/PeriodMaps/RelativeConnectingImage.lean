import ComplexFiberBundle.Geometry.PeriodMaps.ActualDirectImageMap

/-! Connecting maps in the degree-one resolution by all functions.
A primitive is local, its difference from another primitive is a section of K.
The kernel is computed in sections of the associated sheaves over every open. -/

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold TensorProduct ContDiff
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  {A : Type} [AddCommGroup A] {K L : Cech.Coeff X A}

/-- An atlas of local L-primitives, with differences in K. -/
structure LocalPrimitives (K L : Cech.Coeff X A) (D : Opens X) where
  code : Code K D
  reg : ∀ x ∈ D, code.rep x ∈ L x

namespace LocalPrimitives

variable {D B : Opens X}

def Same (a b : LocalPrimitives K L D) : Prop :=
  ∀ x ∈ D, b.code.rep x - a.code.rep x ∈ K x

def space (K L : Cech.Coeff X A) (D : Opens X) : Setoid (LocalPrimitives K L D) where
  r := Same
  iseqv :=
    ⟨fun a x _ => by rw [sub_self]; exact (K x).zero_mem,
     fun {a b} hab x hx => by
       rw [← neg_sub]
       exact (K x).neg_mem (hab x hx),
     fun {a b c} hab hbc x hx => by
       rw [← sub_add_sub_cancel (c.code.rep x) (b.code.rep x) (a.code.rep x)]
       exact (K x).add_mem (hbc x hx) (hab x hx)⟩

/-- Sections of the quotient sheaf L/K (without requiring one lift on D). -/
abbrev Forms (K L : Cech.Coeff X A) (D : Opens X) := Quotient (space K L D)

abbrev form (a : LocalPrimitives K L D) : Forms K L D := Quotient.mk (space K L D) a

def restrict (i : B ≤ D) : Forms K L D → Forms K L B :=
  Quotient.lift (fun a => form ⟨trim i a.code, fun x hx => a.reg x (i hx)⟩)
    (fun _ _ hab => Quotient.sound (show Same _ _ from fun x hx => hab x (i hx)))

/-- Forgetting regularity of the representatives gives the connecting class. -/
def delta : Forms K L D → HOne K D :=
  Quotient.lift (fun a => clQ a.code) (by
    intro a b hab
    apply (eq_classes _ _).mpr
    refine ⟨0, fun x hx => ?_⟩
    rw [sub_zero]
    exact hab x hx)

theorem delta_restrict (i : B ≤ D) (a : Forms K L D) :
    delta (restrict i a) = resH i (delta a) :=
  Quotient.inductionOn a (fun _ => rfl)

variable (h : MapsCoeff K L (AddMonoidHom.id A))

include h in
theorem local_rep (a : LocalPrimitives K L D) (x : X) (hx : x ∈ D) :
    ∃ v : X → A, ∀ᶠ y in 𝓝 x, v ∈ L y ∧ a.code.rep y - v ∈ K y := by
  obtain ⟨v,hv⟩ := a.code.lift x hx
  refine ⟨v, ?_⟩
  filter_upwards [hv,D.isOpen.eventually_mem hx] with y hy hy'
  refine ⟨?_,hy⟩
  have h' : a.code.rep y - v ∈ L y := h y _ hy
  simpa only [sub_sub_cancel] using (L y).sub_mem (a.reg y hy') h'

theorem map_delta (a : Forms K L D) :
    h.mapHOne D (delta a) = clQ (unrestricted L D 0) := by
  refine Quotient.inductionOn a ?_
  intro p
  exact ((zero_iff_global_lift (h.mapCode p.code)).mpr
    ⟨0, fun x hx => by rw [sub_zero]; exact p.reg x hx⟩).symm

/-- An arbitrary section of H¹(K) killed on mapping to H¹(L) comes from
an atlas of L-primitives. The global correction is the unrestricted lift
witnessing vanishing of the image. -/
theorem primitive_of_zero (a : HOne K D)
    (ha : clQ (unrestricted L D 0) = h.mapHOne D a) :
    ∃ b : LocalPrimitives K L D, clQ b.code = a := by
  revert ha
  refine Quot.inductionOn a ?_
  intro p hp
  obtain ⟨v,hv⟩ := (zero_iff_global_lift (h.mapCode p)).mp hp
  let q : Code K D :=
    { rep := fun x => p.rep x - v
      lift := by
        intro x hx
        obtain ⟨w,hw⟩ := p.lift x hx
        refine ⟨w - v, ?_⟩
        filter_upwards [hw] with y hy
        rw [sub_sub_sub_cancel_right]
        exact hy }
  refine ⟨⟨q,hv⟩,(eq_classes q p).mpr ⟨v,fun x _ => ?_⟩⟩
  change p.rep x - (p.rep x - v) - v ∈ K x
  rw [sub_sub_cancel,sub_self]
  exact (K x).zero_mem

variable (hf : Continuous f)

/-- Connecting morphism taking values in the sheafified direct image. -/
def edge (V : Opens S) (a : Forms K L (preOpen hf V)) :
    continuousSections hf K V := continuousEta hf K V (delta a)

def nullSection (L : Cech.Coeff X A) (V : Opens S) : continuousSections hf L V :=
  continuousEta hf L V (clQ (unrestricted L (preOpen hf V) 0))

theorem edge_restrict {U V : Opens S} (i : U ≤ V) (a : Forms K L (preOpen hf V)) :
    continuousRes hf i (edge hf V a) = edge hf U (restrict (pre_le hf i) a) := by
  rw [edge,edge,delta_restrict,continuousRes_eta]

theorem map_edge (V : Opens S) (a : Forms K L (preOpen hf V)) :
    h.mapSections hf V (edge hf V a) = nullSection hf L V := by
  rw [edge, MapsCoeff.mapSections_eta, map_delta]
  rfl

/-- Every L-section on an entire inverse image belongs locally to K. -/
def Saturated (K L : Cech.Coeff X A) : Prop :=
  ∀ (U : Opens S) (z : X → A), (∀ x ∈ preOpen hf U, z ∈ L x) →
    ∀ x ∈ preOpen hf U, z ∈ K x

variable (sat : Saturated hf K L)

include sat h in
theorem agree {U W : Opens S} (a : LocalPrimitives K L (preOpen hf U))
    (b : LocalPrimitives K L (preOpen hf W)) (x : X) (hu : f x ∈ U) (hw : f x ∈ W)
    (e : openGerm hf K U (clQ a.code) hu = openGerm hf K W (clQ b.code) hw) :
    b.code.rep x - a.code.rep x ∈ K x := by
  obtain ⟨V,hx,i,j,he⟩ := (openGerms_equal hf _ _ _ _).mp e
  obtain ⟨z,hz⟩ := (eq_classes (trim (pre_le hf i) a.code) (trim (pre_le hf j) b.code)).mp he
  have hL (y : X) (hy : y ∈ preOpen hf V) : z ∈ L y := by
    have h₁ := (L y).sub_mem (b.reg y (pre_le hf j hy)) (a.reg y (pre_le hf i hy))
    have h₂ : b.code.rep y - a.code.rep y - z ∈ L y := h y _ (hz y hy)
    simpa only [sub_sub_cancel] using (L y).sub_mem h₁ h₂
  have h₃ : b.code.rep x - a.code.rep x - z ∈ K x := hz x hx
  simpa only [sub_add_cancel] using (K x).add_mem h₃ (sat V z hL x hx)

include sat h in
theorem injective_edge (V : Opens S) :
    Function.Injective (edge (K := K) (L := L) hf V) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro p q e
  apply Quotient.sound
  change Same p q
  intro x hx
  exact agree h hf sat p q x hx hx (congrArg (fun u => u.val ⟨f x,hx⟩) e)

/-- A germwise zero image yields a single primitive presentation on a
neighborhood of each base point. -/
theorem local_primitive (V : Opens S) (u : continuousSections hf K V)
    (hu : h.mapSections hf V u = nullSection hf L V) (s : V) :
    ∃ (W : Opens S) (_ : s.val ∈ W) (p : LocalPrimitives K L (preOpen hf W)),
      ∀ (t : V) (ht : t.val ∈ W), u.val t = openGerm hf K W (clQ p.code) ht := by
  obtain ⟨U,hs,a,ha⟩ := u.property s
  have e : openGerm hf L V (clQ (unrestricted L (preOpen hf V) 0)) s.property =
      openGerm hf L U (h.mapHOne _ a) hs :=
    (congrArg (fun b => b.val s) hu.symm).trans (congrArg (h.mapGerm hf s.val) (ha s hs))
  obtain ⟨W,hw,i,j,hj⟩ := (openGerms_equal hf _ _ _ _).mp e
  rw [MapsCoeff.mapHOne_res] at hj
  obtain ⟨p,hp⟩ := primitive_of_zero h (resH (pre_le hf j) a) hj
  refine ⟨W,hw,p,fun t ht => (ha t (j ht)).trans ?_⟩
  rw [hp]
  apply Quot.sound
  exact ⟨j,rfl⟩

include sat in
theorem image_of_kernel (V : Opens S) (u : continuousSections hf K V)
    (hu : h.mapSections hf V u = nullSection hf L V) :
    ∃ a : Forms K L (preOpen hf V), edge hf V a = u := by
  classical
  choose W hw p hp using local_primitive h hf V u hu
  let r : X → X → A := fun x => if hx : f x ∈ V then (p ⟨f x,hx⟩).code.rep x else 0
  have hr (x : X) (hx : f x ∈ V) : r x = (p ⟨f x,hx⟩).code.rep x := by simp [r,hx]
  have compat (s : V) (x : X) (hx : f x ∈ V) (hy : f x ∈ W s) :
      r x - (p s).code.rep x ∈ K x := by
    let t : V := ⟨f x,hx⟩
    rw [hr x hx]
    exact agree h hf sat (p s) (p t) x hy (hw t)
      ((hp s t hy).symm.trans (hp t t (hw t)))
  let q : Code K (preOpen hf V) :=
    { rep := r
      lift := by
        intro x hx
        let s : V := ⟨f x,hx⟩
        obtain ⟨v,hv⟩ := (p s).code.lift x (hw s)
        refine ⟨v,?_⟩
        have ne : x ∈ preOpen hf (V ⊓ W s) := ⟨hx,hw s⟩
        filter_upwards [hv,(preOpen hf (V ⊓ W s)).isOpen.eventually_mem ne] with y hy hz
        rw [← sub_add_sub_cancel (r y) ((p s).code.rep y) v]
        exact (K y).add_mem (compat s y hz.1 hz.2) hy }
  have reg (x : X) (hx : x ∈ preOpen hf V) : q.rep x ∈ L x := by
    change r x ∈ L x
    rw [hr x hx]
    exact (p ⟨f x,hx⟩).reg x (hw ⟨f x,hx⟩)
  refine ⟨form ⟨q,reg⟩, ?_⟩
  apply Subtype.ext
  funext s
  symm
  apply (hp s s (hw s)).trans
  apply (openGerms_equal hf (clQ (p s).code) (clQ q) (hw s) s.property).mpr
  have i : V ⊓ W s ≤ W s := inf_le_right
  have j : V ⊓ W s ≤ V := inf_le_left
  refine ⟨V ⊓ W s,⟨s.property,hw s⟩,i,j,?_⟩
  apply (eq_classes (trim (pre_le hf i) (p s).code) (trim (pre_le hf j) q)).mpr
  refine ⟨0,fun x hx => ?_⟩
  rw [sub_zero]
  exact compat s x hx.1 hx.2

include sat in
/-- Exactness on *all opens*, even for sections that have no global
representative in presheaf cohomology. -/
theorem exact_edge (V : Opens S) (u : continuousSections hf K V) :
    h.mapSections hf V u = nullSection hf L V ↔
      ∃! a : Forms K L (preOpen hf V), edge hf V a = u := by
  constructor
  · intro hu
    obtain ⟨a,ha⟩ := image_of_kernel h hf sat V u hu
    exact ⟨a,ha,fun b hb => injective_edge h hf sat V (hb.trans ha.symm)⟩
  · rintro ⟨a,rfl,_⟩
    exact map_edge h hf V a

end LocalPrimitives

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
