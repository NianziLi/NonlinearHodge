import NonlinearBKNMorphism.Geometry.Suspension.Suspension
import Mathlib.Topology.Covering.Basic

/-! # Deck-coordinate charts from one open sheet -/

noncomputable section
open Set Topology

namespace NonlinearHodge.PaperGeometry.Suspension

variable {S E Γ : Type*} [Group Γ] [MulAction Γ E]
  [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace Γ] [DiscreteTopology Γ]
  [ContinuousConstSMul Γ E]
  (p : E → S) (preserve : ∀ g : Γ, ∀ e : E, p (g • e) = p e)
  {O : Set S} (sheet : O → E)
  (sectionLaw : ∀ s : O, p (sheet s) = s.val)

/-- Translates of one open sheet give all slices of the trivialization. -/
def fromSheet (x : O × Γ) : {e : E // p e ∈ O} :=
  ⟨x.2 • sheet x.1, by rw [preserve, sectionLaw]; exact x.1.property⟩

omit [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [ContinuousConstSMul Γ E] in
/-- Deck action free and transitive on each fiber makes the translated
sheet coordinates bijective. -/
theorem fromSheet_bijective
    (free : ∀ (a : E) (g h : Γ), g • a = h • a → g = h)
    (transitive : ∀ a b : E, p a = p b → ∃ g : Γ, g • a = b) :
    Function.Bijective (fromSheet p preserve sheet sectionLaw) := by
  constructor
  · intro x y h
    have e : x.2 • sheet x.1 = y.2 • sheet y.1 := congrArg Subtype.val h
    have eq : x.1 = y.1 := by
      apply Subtype.ext
      have hh := congrArg p e
      simpa only [preserve, sectionLaw] using hh
    apply Prod.ext eq
    rw [eq] at e
    exact free _ _ _ e
  · intro x
    let s : O := ⟨p x.val, x.property⟩
    obtain ⟨g, hg⟩ := transitive (sheet s) x.val (sectionLaw s)
    exact ⟨(s,g), Subtype.ext hg⟩

theorem continuous_fromSheet (smooth : Continuous sheet) :
    Continuous (fromSheet p preserve sheet sectionLaw) := by
  apply Continuous.subtype_mk
  apply continuous_prod_of_discrete_right.mpr
  intro g
  exact (continuous_const_smul g).comp smooth

omit [DiscreteTopology Γ] in
theorem isOpenMap_fromSheet (openSheet : IsOpenMap sheet) :
    IsOpenMap (fromSheet p preserve sheet sectionLaw) := by
  intro U hU
  let slice (g : Γ) : Set O := (fun s => (s,g)) ⁻¹' U
  let F (g : Γ) : E → E := fun e => g • e
  have rel : (fromSheet p preserve sheet sectionLaw) '' U =
      Subtype.val ⁻¹' (⋃ g : Γ, (F g ∘ sheet) '' slice g) := by
    ext x
    constructor
    · rintro ⟨⟨s,g⟩, hs, rfl⟩
      exact mem_iUnion.mpr ⟨g, ⟨s, hs, rfl⟩⟩
    · intro h
      obtain ⟨g, s, hs, he⟩ := mem_iUnion.mp h
      exact ⟨(s,g), hs, Subtype.ext he⟩
  rw [rel]
  apply continuous_subtype_val.isOpen_preimage
  apply isOpen_iUnion
  intro g
  rw [image_comp]
  exact isOpenMap_smul g _ (openSheet _ (hU.preimage (continuous_id.prodMk continuous_const)))

/-- A single open sheet plus a free and fiber-transitive deck action
supplies the deck charts used in the diagonal quotient construction. -/
def deckChartOfSheet (smooth : Continuous sheet) (openSheet : IsOpenMap sheet)
    (free : ∀ (a : E) (g h : Γ), g • a = h • a → g = h)
    (transitive : ∀ a b : E, p a = p b → ∃ g : Γ, g • a = b) :
    DeckChart p preserve O := by
  let e := (Equiv.ofBijective (fromSheet p preserve sheet sectionLaw)
    (fromSheet_bijective p preserve sheet sectionLaw free transitive)).toHomeomorphOfContinuousOpen
      (continuous_fromSheet p preserve sheet sectionLaw smooth)
      (isOpenMap_fromSheet p preserve sheet sectionLaw openSheet)
  refine ⟨e.symm, ?_, ?_⟩
  · intro x
    have h := congrArg (fun y : {e : E // p e ∈ O} => p y.val) (e.apply_symm_apply x)
    change p ((e.symm x).2 • sheet (e.symm x).1) = p x.val at h
    rwa [preserve, sectionLaw] at h
  · intro g x
    let y : {e : E // p e ∈ O} := ⟨g • x.val, (preserve g x.val).symm ▸ x.property⟩
    have he : e ((e.symm x).1, g * (e.symm x).2) = y := by
      apply Subtype.ext
      have eq := congrArg Subtype.val (e.apply_symm_apply x)
      change (e.symm x).2 • sheet (e.symm x).1 = x.val at eq
      change (g * (e.symm x).2) • sheet (e.symm x).1 = g • x.val
      rw [mul_smul, eq]
    exact congrArg Prod.snd (e.symm_apply_eq.mpr he.symm)


/-- The actual covering-map trivializations produce open local sections.
Combining them with the regular deck action avoids assuming separate
equivariant chart data for the suspension. -/
theorem exists_deckChart_of_covering (cover : IsCoveringMap p) (onto : Function.Surjective p)
    (free : ∀ (a : E) (g h : Γ), g • a = h • a → g = h)
    (transitive : ∀ a b : E, p a = p b → ∃ g : Γ, g • a = b) (x : S) :
    ∃ O : Set S, x ∈ O ∧ IsOpen O ∧ Nonempty (DeckChart p preserve O) := by
  obtain ⟨base, hbase⟩ := onto x
  let F := p ⁻¹' ({x} : Set S)
  have : DiscreteTopology F := (cover x).1
  let q : F := ⟨base, hbase⟩
  have : Nonempty F := ⟨q⟩
  let e := (cover x).toTrivialization
  let O := e.baseSet
  let b : {a : E // p a ∈ O} ≃ₜ O × F := e.preimageHomeomorph Subset.rfl
  let σ (s : O) := (b.symm (s,q)).val
  have sigmaLaw (s : O) : p (σ s) = s.val := by
    have h := congrArg (fun z : O × F => z.1.val) (b.apply_symm_apply (s,q))
    change (e (b.symm (s,q)).val).1 = s.val at h
    exact (e.proj_toFun _ (e.mem_source.mpr (b.symm (s,q)).property)).symm.trans h
  have hσ : Continuous σ :=
    (b.symm.continuous_toFun.comp (continuous_id.prodMk continuous_const)).subtype_val
  have hslice : IsOpenMap (fun s : O => (s,q)) := by
    intro V hV
    have eq : (fun s : O => (s,q)) '' V = V ×ˢ ({q} : Set F) := by
      ext z
      rcases z with ⟨s,v⟩
      constructor
      · rintro ⟨t, ht, ht'⟩
        have h₁ : t = s := congrArg Prod.fst ht'
        have h₂ : q = v := congrArg Prod.snd ht'
        exact ⟨h₁ ▸ ht, h₂.symm⟩
      · rintro ⟨hs, rfl⟩
        exact ⟨s, hs, rfl⟩
    rw [eq]
    exact hV.prod (isOpen_discrete _)
  have hopen : IsOpen (p ⁻¹' O) := e.open_baseSet.preimage cover.continuous
  have hsOpen : IsOpenMap σ :=
    hopen.isOpenEmbedding_subtypeVal.isOpenMap.comp (b.symm.isOpenMap.comp hslice)
  exact ⟨O, (cover x).mem_toTrivialization_baseSet, e.open_baseSet,
    ⟨deckChartOfSheet p preserve σ sigmaLaw hσ hsOpen free transitive⟩⟩

end NonlinearHodge.PaperGeometry.Suspension
