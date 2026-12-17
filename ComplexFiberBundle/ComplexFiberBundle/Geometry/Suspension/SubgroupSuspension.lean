import ComplexFiberBundle.Topology.Coverings.DeckChart
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Connected.PathConnected

/-! # The intermediate cover obtained by restricting a deck action -/

noncomputable section
open Set Topology TopologicalSpace

namespace NonlinearHodge.PaperGeometry.Suspension

universe u
variable {Γ Z : Type u} [Group Γ] [MulAction Γ Z]
variable (H : Subgroup Γ)

/-- The map of orbit spaces induced by the inclusion of a subgroup. -/
def restrictOrbits : Quotient (MulAction.orbitRel H Z) → Quotient (MulAction.orbitRel Γ Z) :=
  Quotient.map' id fun _ _ h => by
    obtain ⟨g,hg⟩ := h
    exact ⟨g.val,hg⟩

theorem restrictOrbits_surjective : Function.Surjective (restrictOrbits (Z := Z) H) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ z => exact ⟨Quotient.mk _ z,rfl⟩

/-- In a free orbit, the lifts to the smaller orbit space are indexed
by left subgroup orbits of deck transformations. -/
def restrictOrbits_fiberEquiv (z : Z)
    (free : ∀ g h : Γ, g • z = h • z → g = h) :
    Quotient (MulAction.orbitRel H Γ) ≃
      (restrictOrbits H ⁻¹' {Quotient.mk (MulAction.orbitRel Γ Z) z}) := by
  let F (g : Γ) : (restrictOrbits H ⁻¹' {Quotient.mk (MulAction.orbitRel Γ Z) z}) :=
    ⟨Quotient.mk _ (g • z), Quotient.sound ⟨g,rfl⟩⟩
  let Q : Quotient (MulAction.orbitRel H Γ) → (restrictOrbits H ⁻¹' {Quotient.mk (MulAction.orbitRel Γ Z) z}) :=
    Quotient.lift F (fun g h r => by
    obtain ⟨k,hk⟩ := r
    apply Subtype.ext
    apply Quotient.sound
    refine ⟨k,?_⟩
    change k.val • (h • z) = g • z
    rw [← mul_smul, show k.val * h = g from hk])
  refine Equiv.ofBijective Q ⟨?_,?_⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | _ g =>
      induction b using Quotient.inductionOn with
      | _ h =>
        intro e
        obtain ⟨k,hk⟩ := Quotient.exact (congrArg Subtype.val e)
        apply Quotient.sound
        refine ⟨k,free (k.val * h) g ?_⟩
        rw [mul_smul]
        exact hk
  · rintro ⟨a,ha⟩
    induction a using Quotient.inductionOn with
    | _ w =>
      obtain ⟨g,hg⟩ := Quotient.exact ha
      refine ⟨Quotient.mk _ g,Subtype.ext ?_⟩
      exact congrArg (Quotient.mk (MulAction.orbitRel H Z)) hg

/-- The index of the subgroup counts the sheets of the intermediate cover. -/
theorem restrictOrbits_finiteFiber [H.FiniteIndex] (z : Z)
    (free : ∀ g h : Γ, g • z = h • z → g = h) :
    Finite (restrictOrbits H ⁻¹' {Quotient.mk (MulAction.orbitRel Γ Z) z}) := by
  let e : Quotient (MulAction.orbitRel H Γ) ≃ Γ ⧸ H :=
    Equiv.ofBijective
      (Quotient.lift (fun g : Γ => (↑g⁻¹ : Γ ⧸ H)) (fun g h r => by
        obtain ⟨k,hk⟩ := r
        change k.val * h = g at hk
        rw [← hk, mul_inv_rev]
        exact QuotientGroup.eq.mpr (by simp [mul_assoc])))
      (by
        constructor
        · intro x y
          induction x using Quotient.inductionOn with
          | _ g =>
            induction y using Quotient.inductionOn with
            | _ h =>
              intro eq
              have hr := QuotientGroup.eq.mp (show (↑g⁻¹ : Γ ⧸ H) = ↑h⁻¹ from eq)
              apply Quotient.sound
              refine ⟨⟨(g⁻¹)⁻¹ * h⁻¹,hr⟩,?_⟩
              simp [mul_assoc]
        · intro x
          induction x using Quotient.inductionOn with
          | _ g =>
            refine ⟨Quotient.mk _ g⁻¹,?_⟩
            change (↑(g⁻¹)⁻¹ : Γ ⧸ H) = ↑g
            rw [inv_inv])
  exact Finite.of_injective (e ∘ (restrictOrbits_fiberEquiv H z free).symm)
    (e.injective.comp (restrictOrbits_fiberEquiv H z free).symm.injective)

variable [TopologicalSpace Z] [ContinuousConstSMul Γ Z]

local instance instContinuousConstSMulSubtypeMemSubgroup_paperGeometry : ContinuousConstSMul H Z where
  continuous_const_smul h := continuous_const_smul h.val

omit [ContinuousConstSMul Γ Z] in
theorem restrictOrbits_continuous : Continuous (restrictOrbits (Z := Z) H) :=
  continuous_quot_mk.quotient_lift _

theorem restrictOrbits_isOpenMap : IsOpenMap (restrictOrbits (Z := Z) H) := by
  intro U hU
  have eq : restrictOrbits (Z := Z) H '' U =
      Quotient.mk (MulAction.orbitRel Γ Z) '' (Quotient.mk (MulAction.orbitRel H Z) ⁻¹' U) := by
    change restrictOrbits (Z := Z) H '' U =
      (restrictOrbits H ∘ Quotient.mk (MulAction.orbitRel H Z)) ''
        (Quotient.mk (MulAction.orbitRel H Z) ⁻¹' U)
    rw [image_comp, Quotient.mk_surjective.image_preimage]
  rw [eq]
  exact isOpenMap_quotient_mk'_mul _ (hU.preimage continuous_quot_mk)

/-- An open sheet of the original action also gives an open sheet for the
projection from the smaller orbit space. -/
theorem restrictOrbits_isLocalHomeomorph
    (sheets : ∀ z : Z, ∃ W : Set Z, IsOpen W ∧ z ∈ W ∧
      InjOn (Quotient.mk (MulAction.orbitRel Γ Z)) W) :
    IsLocalHomeomorph (restrictOrbits (Z := Z) H) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  induction x using Quotient.inductionOn with
  | _ z =>
    obtain ⟨W,hW,hz,injW⟩ := sheets z
    let U := Quotient.mk (MulAction.orbitRel H Z) '' W
    have hU : IsOpen U := isOpenMap_quotient_mk'_mul _ hW
    refine ⟨U,hU.mem_nhds ⟨z,hz,rfl⟩,?_⟩
    apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    refine ⟨(restrictOrbits_continuous H).comp continuous_subtype_val, ?_,
      (restrictOrbits_isOpenMap H).comp hU.isOpenEmbedding_subtypeVal.isOpenMap⟩
    rintro ⟨a,⟨x,hx,rfl⟩⟩ ⟨b,⟨y,hy,rfl⟩⟩ eq
    have hxy := injW hx hy eq
    subst y
    rfl

/-- For a free action preserving a covering projection, a sheet of that
covering is injective in the orbit space, as is its product with the fiber. -/
theorem suspension_sheets {E S Y : Type u} [MulAction Γ E] [MulAction Γ Y]
    [TopologicalSpace E] [TopologicalSpace S] [TopologicalSpace Y]
    (p : E → S) (cover : IsLocalHomeomorph p)
    (preserve : ∀ (g : Γ) (a : E), p (g • a) = p a)
    (free : ∀ (a : E) (g : Γ), g • a = a → g = 1) :
    ∀ z : E × Y, ∃ W : Set (E × Y), IsOpen W ∧ z ∈ W ∧
      InjOn (Quotient.mk (MulAction.orbitRel Γ (E × Y))) W := by
  intro z
  obtain ⟨C,hz,hC⟩ := cover z.1
  refine ⟨C.source ×ˢ univ,C.open_source.prod isOpen_univ,⟨hz,mem_univ _⟩,?_⟩
  intro x hx y hy he
  obtain ⟨g,hg⟩ := Quotient.exact he
  have e : g • y.1 = x.1 := congrArg Prod.fst hg
  have ep : p x.1 = p y.1 := e ▸ preserve g y.1
  have ex : x.1 = y.1 := C.injOn hx.1 hy.1 (by rwa [← hC])
  rw [ex] at e
  simpa [free y.1 g e] using hg.symm

section Cover

local notation "XΓ" => Quotient (MulAction.orbitRel Γ Z)
local notation "XH" => Quotient (MulAction.orbitRel H Z)
local notation "I" => Quotient (MulAction.orbitRel H Γ)
local notation "πΓ" => Quotient.mk (MulAction.orbitRel Γ Z)
local notation "πH" => Quotient.mk (MulAction.orbitRel H Z)

omit [TopologicalSpace Z] [ContinuousConstSMul Γ Z] in
private theorem fiberEquiv_mk (z : Z) (free : ∀ g h : Γ, g • z = h • z → g = h) (g : Γ) :
    ((restrictOrbits_fiberEquiv H z free) (Quotient.mk (MulAction.orbitRel H Γ) g)).val =
      πH (g • z) := rfl

/-- The quotient of a free action with open sheets by a subgroup covers
the full orbit space. This statement holds for non-normal subgroups. -/
theorem restrictOrbits_isCoveringMap
    (free : ∀ (z : Z) (g h : Γ), g • z = h • z → g = h)
    (sheets : ∀ z : Z, ∃ W : Set Z, IsOpen W ∧ z ∈ W ∧ InjOn πΓ W) :
    IsCoveringMap (restrictOrbits (Z := Z) H) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ z =>
    obtain ⟨W,hW,hz,inj⟩ := sheets z
    let V : Set XΓ := πΓ '' W
    have hV : IsOpen V := isOpenMap_quotient_mk'_mul _ hW
    let B : Opens XΓ := ⟨V,hV⟩
    let A : Opens XH := ⟨restrictOrbits H ⁻¹' V, hV.preimage (restrictOrbits_continuous H)⟩
    let : TopologicalSpace I := ⊥
    have : DiscreteTopology I := ⟨rfl⟩
    let base (w : W) : V := ⟨πΓ w.val,⟨w.val,w.property,rfl⟩⟩
    have hb : Function.Bijective base := by
      constructor
      · intro a b e
        exact Subtype.ext (inj a.property b.property (congrArg Subtype.val e))
      · rintro ⟨v,⟨w,hw,rfl⟩⟩
        exact ⟨⟨w,hw⟩,rfl⟩
    have ho : IsOpenMap base := by
      apply (hV.isOpenEmbedding_subtypeVal.isOpenMap_iff (f := base)).mpr
      exact isOpenMap_quotient_mk'_mul.comp hW.isOpenEmbedding_subtypeVal.isOpenMap
    let b := (Equiv.ofBijective base hb).toHomeomorphOfContinuousOpen
      ((continuous_quot_mk.comp continuous_subtype_val).subtype_mk _) ho
    let F (p : W × I) : A :=
      ⟨(restrictOrbits_fiberEquiv H p.1.val (free p.1.val) p.2).val,
        ⟨p.1.val,p.1.property,(restrictOrbits_fiberEquiv H p.1.val (free p.1.val) p.2).property.symm⟩⟩
    have projF (p : W × I) : restrictOrbits H (F p).val = πΓ p.1.val :=
      (restrictOrbits_fiberEquiv H p.1.val (free p.1.val) p.2).property
    have form (w : W) (i : I) : (F (w,i)).val = πH (i.out • w.val) := by
      have h := fiberEquiv_mk H w.val (free w.val) i.out
      simpa only [Quotient.out_eq] using h
    have hF : Function.Bijective F := by
      constructor
      · rintro ⟨w,i⟩ ⟨v,j⟩ e
        have e' : πΓ w.val = πΓ v.val := by
          rw [← projF (w,i), ← projF (v,j), e]
        have ew : w = v := Subtype.ext (inj w.property v.property e')
        subst v
        have ei : i = j := (restrictOrbits_fiberEquiv H w.val (free w.val)).injective
          (Subtype.ext (congrArg (fun a : A => a.val) e))
        rw [ei]
      · rintro ⟨a,⟨w,hw,hw'⟩⟩
        let q : restrictOrbits H ⁻¹' {πΓ w} := ⟨a,hw'.symm⟩
        obtain ⟨i,hi⟩ := (restrictOrbits_fiberEquiv H w (free w)).surjective q
        exact ⟨(⟨w,hw⟩,i),Subtype.ext (congrArg (fun t : restrictOrbits H ⁻¹' {πΓ w} => t.val) hi)⟩
    have Fc : Continuous F := by
      apply continuous_induced_rng.mpr
      apply continuous_prod_of_discrete_right.mpr
      intro i
      have h : (fun w : W => (F (w,i)).val) = fun w => πH (i.out • w.val) :=
        funext fun w => form w i
      change Continuous (fun w : W => (F (w,i)).val)
      rw [h]
      exact continuous_quot_mk.comp ((continuous_const_smul i.out).comp continuous_subtype_val)
    have Fo : IsOpenMap F := by
      intro U hU
      have e : F '' U = Subtype.val ⁻¹' ⋃ i : I,
          (fun w : W => πH (i.out • w.val)) '' ((fun w : W => (w,i)) ⁻¹' U) := by
        ext a
        constructor
        · rintro ⟨⟨w,i⟩,h,rfl⟩
          exact mem_iUnion.mpr ⟨i,w,h,(form w i).symm⟩
        · intro h
          obtain ⟨i,w,hw,e⟩ := mem_iUnion.mp h
          exact ⟨(w,i),hw,Subtype.ext ((form w i).trans e)⟩
      rw [e]
      apply continuous_subtype_val.isOpen_preimage
      apply isOpen_iUnion
      intro i
      have openImage : IsOpenMap (fun w : W => πH (i.out • w.val)) :=
        isOpenMap_quotient_mk'_mul.comp ((isOpenMap_smul i.out).comp hW.isOpenEmbedding_subtypeVal.isOpenMap)
      exact openImage _ (hU.preimage (continuous_id.prodMk continuous_const))
    let HH := (Equiv.ofBijective F hF).toHomeomorphOfContinuousOpen Fc Fo
    let K : A ≃ₜ B × I := HH.symm.trans (b.prodCongr (Homeomorph.refl I))
    have even : IsEvenlyCovered (restrictOrbits (Z := Z) H) (πΓ z) I := by
      refine ⟨inferInstance, V, ⟨z,hz,rfl⟩, hV, A.isOpen, K, ?_⟩
      intro a
      have hf := projF (HH.symm a)
      change restrictOrbits H (HH (HH.symm a)).val = _ at hf
      rw [HH.apply_symm_apply] at hf
      exact hf.symm
    exact even.to_isEvenlyCovered_preimage

end Cover

section RestrictSuspension

variable {E S Y Y' : Type u} [MulAction Γ E] [MulAction Γ Y] [MulAction Γ Y']

/-- Restricting a suspension to the intermediate cover obtained from a
subgroup gives the natural covering map on the total spaces. -/
theorem restrictSuspension_isCoveringMap
    [TopologicalSpace E] [TopologicalSpace S] [TopologicalSpace Y]
    [ContinuousConstSMul Γ E] [ContinuousConstSMul Γ Y]
    (p : E → S) (cover : IsCoveringMap p)
    (preserve : ∀ (g : Γ) (a : E), p (g • a) = p a)
    (free : ∀ (a : E) (g h : Γ), g • a = h • a → g = h) :
    IsCoveringMap (restrictOrbits (Z := E × Y) H) :=
  restrictOrbits_isCoveringMap H (fun z g h e => free z.1 g h (congrArg Prod.fst e))
    (suspension_sheets p cover.isLocalHomeomorph preserve
      (fun a g hg => free a g 1 (hg.trans (one_smul Γ a).symm)))

/-- The underlying map of any equivariant fiber morphism commutes with
restriction to the subgroup cover on the actual diagonal quotients. -/
theorem restrictSuspension_mapFiber_commutes (f : Y → Y')
    (eqv : ∀ (g : Γ) (y : Y), f (g • y) = g • f y) :
    restrictOrbits (Z := E × Y') H ∘ mapFiber (Γ := H) (E := E) f (fun h => eqv h.val) =
      mapFiber (Γ := Γ) (E := E) f eqv ∘ restrictOrbits (Z := E × Y) H := by
  funext x
  induction x using Quotient.inductionOn with
  | _ v => rfl

end RestrictSuspension

section FiniteIndex

variable {G : Type u} [Group G] (σ : Γ →* G) (C : Subgroup G)

/-- Pulling back a finite-index subgroup along the auxiliary monodromy
representation produces a finite-index subgroup of the deck group. -/
theorem finiteIndex_monodromy_comap [C.FiniteIndex] : (C.comap σ).FiniteIndex := by
  let φ : Γ ⧸ C.comap σ → G ⧸ C := Quotient.map' σ (fun g h r => by
    apply QuotientGroup.leftRel_apply.mpr
    have hr : σ (g⁻¹ * h) ∈ C := QuotientGroup.leftRel_apply.mp r
    simpa only [map_mul,map_inv] using hr)
  have inj : Function.Injective φ := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ g =>
      induction y using Quotient.inductionOn with
      | _ h =>
        intro e
        apply QuotientGroup.eq.mpr
        have he := QuotientGroup.eq.mp (show (↑(σ g) : G ⧸ C) = ↑(σ h) from e)
        show σ (g⁻¹ * h) ∈ C
        rwa [map_mul,map_inv]
  have := Finite.of_injective φ inj
  exact Subgroup.finiteIndex_of_finite_quotient

end FiniteIndex

section BaseCover

variable {E S : Type u} [TopologicalSpace E] [TopologicalSpace S] [MulAction Γ E]
variable [ContinuousConstSMul Γ E]
variable (p : E → S) (preserve : ∀ (g : Γ) (a : E), p (g • a) = p a)

/-- The quotient of a regular covering by its full deck group identifies
with the original base. -/
def baseOrbitHomeomorph (cover : IsCoveringMap p) (onto : Function.Surjective p)
    (transitive : ∀ a b : E, p a = p b → ∃ g : Γ, g • a = b) :
    Quotient (MulAction.orbitRel Γ E) ≃ₜ S := by
  let f := Quotient.lift p (fun a b (h : MulAction.orbitRel Γ E a b) => by
    obtain ⟨g,hg⟩ := h
    exact hg ▸ preserve g b)
  have hf : Function.Bijective f := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with
      | _ a =>
        induction b using Quotient.inductionOn with
        | _ b =>
          intro hab
          exact Quotient.sound (transitive b a hab.symm)
    · intro s
      obtain ⟨a,ha⟩ := onto s
      exact ⟨Quotient.mk _ a,ha⟩
  have ho : IsOpenMap f := by
    intro U hU
    have eq : f '' U = p '' (Quotient.mk (MulAction.orbitRel Γ E) ⁻¹' U) := by
      change f '' U = (f ∘ Quotient.mk (MulAction.orbitRel Γ E)) ''
        (Quotient.mk (MulAction.orbitRel Γ E) ⁻¹' U)
      rw [image_comp,Quotient.mk_surjective.image_preimage]
    rw [eq]
    exact cover.isOpenMap _ (hU.preimage continuous_quot_mk)
  exact (Equiv.ofBijective f hf).toHomeomorphOfContinuousOpen (cover.continuous.quotient_lift _) ho

/-- The projection of the intermediate orbit space to the original base. -/
def subgroupProjection : Quotient (MulAction.orbitRel H E) → S :=
  Quotient.lift p (fun a b (h : MulAction.orbitRel H E a b) => by
    obtain ⟨g,hg⟩ := h
    exact hg ▸ preserve g.val b)

omit [TopologicalSpace E] [TopologicalSpace S] [ContinuousConstSMul Γ E] in
theorem subgroupProjection_surjective (onto : Function.Surjective p) :
    Function.Surjective (subgroupProjection H p preserve) := by
  intro s
  obtain ⟨a,ha⟩ := onto s
  exact ⟨Quotient.mk _ a,ha⟩

theorem isCoveringMap_comp_homeomorph {M N B : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace B]
    {f : M → N} (cov : IsCoveringMap f) (h : N ≃ₜ B) :
    IsCoveringMap (h ∘ f) :=
  cov.homeomorph_comp h

omit [ContinuousConstSMul Γ E] in
private theorem subgroupProjection_comp (cover : IsCoveringMap p) (onto : Function.Surjective p)
    (transitive : ∀ a b : E, p a = p b → ∃ g : Γ, g • a = b) :
    subgroupProjection H p preserve = baseOrbitHomeomorph p preserve cover onto transitive ∘ restrictOrbits H := by
  funext x
  induction x using Quotient.inductionOn with
  | _ a => rfl

/-- The subgroup construction yields a genuine covering of the base. -/
theorem subgroupProjection_isCoveringMap (cover : IsCoveringMap p) (onto : Function.Surjective p)
    (free : ∀ (a : E) (g h : Γ), g • a = h • a → g = h)
    (transitive : ∀ a b : E, p a = p b → ∃ g : Γ, g • a = b) :
    IsCoveringMap (subgroupProjection H p preserve) := by
  have sheets (a : E) : ∃ W : Set E, IsOpen W ∧ a ∈ W ∧ InjOn (Quotient.mk (MulAction.orbitRel Γ E)) W := by
    obtain ⟨C,ha,hC⟩ := cover.isLocalHomeomorph a
    refine ⟨C.source,C.open_source,ha,?_⟩
    intro x hx y hy he
    obtain ⟨g,hg⟩ := Quotient.exact he
    have ep : p x = p y := hg ▸ preserve g y
    exact C.injOn hx hy (by rwa [← hC])
  rw [subgroupProjection_comp H p preserve cover onto transitive]
  exact isCoveringMap_comp_homeomorph (restrictOrbits_isCoveringMap H free sheets)
    (baseOrbitHomeomorph p preserve cover onto transitive)

omit [ContinuousConstSMul Γ E] in
/-- Finite index yields finite fibers over the original base. -/
theorem subgroupProjection_finiteFiber [H.FiniteIndex]
    (cover : IsCoveringMap p) (onto : Function.Surjective p)
    (free : ∀ (a : E) (g h : Γ), g • a = h • a → g = h)
    (transitive : ∀ a b : E, p a = p b → ∃ g : Γ, g • a = b) (s : S) :
    Finite (subgroupProjection H p preserve ⁻¹' {s}) := by
  obtain ⟨a,ha⟩ := onto s
  rw [← ha,subgroupProjection_comp H p preserve cover onto transitive]
  have eq : (baseOrbitHomeomorph p preserve cover onto transitive ∘ restrictOrbits H) ⁻¹' {p a} =
      restrictOrbits H ⁻¹' {Quotient.mk (MulAction.orbitRel Γ E) a} := by
    ext z
    change baseOrbitHomeomorph p preserve cover onto transitive (restrictOrbits H z) = p a ↔
      restrictOrbits H z = Quotient.mk (MulAction.orbitRel Γ E) a
    have h : baseOrbitHomeomorph p preserve cover onto transitive (Quotient.mk _ a) = p a := rfl
    rw [← h, (baseOrbitHomeomorph p preserve cover onto transitive).injective.eq_iff]
  rw [eq]
  exact restrictOrbits_finiteFiber H a (free a)

omit [TopologicalSpace S] [ContinuousConstSMul Γ E] in
/-- A connected covering stays connected after passing to the subgroup quotient. -/
theorem subgroupCover_pathConnected [PathConnectedSpace E] :
    PathConnectedSpace (Quotient (MulAction.orbitRel H E)) :=
  Quotient.mk_surjective.pathConnectedSpace continuous_quot_mk

end BaseCover

section AuxiliaryMonodromy

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The identity component of a topological group, as a subgroup. -/
def identityComponent (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Subgroup G where
  carrier := connectedComponent (1 : G)
  one_mem' := mem_connectedComponent
  mul_mem' {a b} ha hb := by
    let C := connectedComponent (1 : G)
    let mul (p : G × G) := p.1 * p.2
    have hmul : Continuous mul := continuous_fst.mul continuous_snd
    have hc : IsPreconnected (mul '' (C ×ˢ C)) :=
      (isPreconnected_connectedComponent.prod isPreconnected_connectedComponent).image mul hmul.continuousOn
    have h1 : (1 : G) ∈ mul '' (C ×ˢ C) := by
      exact ⟨(1,1),⟨mem_connectedComponent,mem_connectedComponent⟩,one_mul _⟩
    exact hc.subset_connectedComponent h1 ⟨(a,b),⟨ha,hb⟩,rfl⟩
  inv_mem' {a} ha := by
    have h := continuous_inv.mapsTo_connectedComponent (1 : G) ha
    simpa only [inv_one] using h

/-- The identity component is invariant under conjugation. -/
instance identityComponent_normal : (identityComponent G).Normal := by
  constructor
  intro a ha g
  have h : Continuous (fun z : G => g * z * g⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hm := h.mapsTo_connectedComponent (1 : G) ha
  change g * a * g⁻¹ ∈ connectedComponent (1 : G)
  simpa using hm

end AuxiliaryMonodromy

section RestrictedMonodromy

variable {G : Type u} [Group G] [TopologicalSpace G] (σ : Γ →* G) (C : Subgroup G)

/-- The monodromy after passage to the base cover for the preimage of C. -/
def restrictedMonodromy : C.comap σ →* C where
  toFun g := ⟨σ g.val,g.property⟩
  map_one' := Subtype.ext (map_one σ)
  map_mul' g h := Subtype.ext (map_mul σ g.val h.val)

/-- Density restricts to an open subgroup in the topology in which
density was asserted, including the Zariski topology. -/
theorem restrictedMonodromy_dense (dense : DenseRange σ) (openC : IsOpen (C : Set G)) :
    DenseRange (restrictedMonodromy σ C) := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  let V := Subtype.val '' U
  have hv : IsOpen V := openC.isOpenEmbedding_subtypeVal.isOpenMap _ hU
  obtain ⟨a,ha⟩ := hne
  have hvne : V.Nonempty := ⟨a.val,a,ha,rfl⟩
  obtain ⟨b,hb⟩ := dense_iff_inter_open.mp dense V hv hvne
  obtain ⟨⟨w,hw,rfl⟩,g,hg⟩ := hb
  have gm : g ∈ C.comap σ := by
    change σ g ∈ C
    rw [hg]
    exact w.property
  exact ⟨w,hw,⟨⟨g,gm⟩,Subtype.ext hg⟩⟩

end RestrictedMonodromy

end NonlinearHodge.PaperGeometry.Suspension
