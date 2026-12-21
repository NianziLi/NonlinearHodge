import NonlinearBKNMorphism.Geometry.Suspension.SuspensionHolomorphicTransport

/-! # The geometric equivalence from a simply connected regular covering -/

noncomputable section
open CategoryTheory

namespace NonlinearHodge.PaperGeometry.Suspension

universe u
variable {S E Γ : Type u} [TopologicalSpace E] [TopologicalSpace S] [Group Γ]
  [MulAction Γ E] [ContinuousConstSMul Γ E] {p : E → S} (cover : IsCoveringMap p)
  (invariant : ∀ g : Γ, ∀ z : E, p (g • z) = p z)
  (frame : (s : S) → CoverFiber p s)
  (free : ∀ s (g : Γ), g • (frame s).val = (frame s).val → g = 1)
  (transitive : ∀ s (b : CoverFiber p s), ∃ g : Γ, g • (frame s).val = b.val)

/-- Deck displacement of the endpoint relative to the chosen two lifts. -/
def displacement {s t : S} (γ : Path s t) : Γ :=
  (transitive t (coverEndpoint cover γ (frame s))).choose

omit [ContinuousConstSMul Γ E] in
theorem displacement_spec {s t : S} (γ : Path s t) :
    displacement cover frame transitive γ • (frame t).val = (coverEndpoint cover γ (frame s)).val :=
  (transitive t (coverEndpoint cover γ (frame s))).choose_spec

include free in
omit [TopologicalSpace E] [TopologicalSpace S] [ContinuousConstSMul Γ E] in
theorem frame_free {s : S} {g h : Γ} (hg : g • (frame s).val = h • (frame s).val) : g = h := by
  have eq := congrArg (fun z : E => h⁻¹ • z) hg
  simp only [smul_smul, inv_mul_cancel, one_smul] at eq
  have he := free s _ eq
  exact (inv_mul_eq_one.mp he).symm

include free in
omit [ContinuousConstSMul Γ E] in
theorem displacement_eq_of_lift {s t : S} (γ : Path s t) (g : Γ)
    (h : (coverEndpoint cover γ (frame s)).val = g • (frame t).val) :
    displacement cover frame transitive γ = g :=
  frame_free frame free ((displacement_spec cover frame transitive γ).trans h)

include free in
omit [ContinuousConstSMul Γ E] in
theorem displacement_homotopic {s t : S} {γ δ : Path s t} (h : γ.Homotopic δ) :
    displacement cover frame transitive γ = displacement cover frame transitive δ := by
  apply displacement_eq_of_lift cover frame free transitive
  rw [coverEndpoint_homotopic cover h, displacement_spec]

include free in
omit [ContinuousConstSMul Γ E] in
theorem displacement_refl (s : S) : displacement cover frame transitive (Path.refl s) = 1 := by
  apply displacement_eq_of_lift cover frame free transitive
  rw [coverEndpoint_refl, one_smul]

include free invariant in
theorem displacement_trans {s t u : S} (γ : Path s t) (δ : Path t u) :
    displacement cover frame transitive (γ.trans δ) =
      displacement cover frame transitive γ * displacement cover frame transitive δ := by
  apply displacement_eq_of_lift cover frame free transitive
  let g := displacement cover frame transitive γ
  have h : coverEndpoint cover γ (frame s) = deckOnFiber invariant g (frame t) :=
    Subtype.ext (displacement_spec cover frame transitive γ).symm
  rw [coverEndpoint_trans, h, coverEndpoint_equivariant, mul_smul, displacement_spec]
  rfl

/-- Inverse displacement gives the correct composition order in the
one-object category of the deck group. -/
def deckFunctor : FundamentalGroupoid S ⥤ SingleObj Γ where
  obj _ := SingleObj.star Γ
  map {s t} a := Quotient.lift (fun γ : Path s.as t.as => (displacement cover frame transitive γ)⁻¹)
    (fun _ _ h => congrArg Inv.inv (displacement_homotopic cover frame free transitive h)) a
  map_id s := by
    change (displacement cover frame transitive (Path.refl s.as))⁻¹ = 1
    rw [displacement_refl cover frame free transitive, inv_one]
  map_comp a b := by
    induction a using Quotient.inductionOn with
    | h γ =>
      induction b using Quotient.inductionOn with
      | h δ =>
        change (displacement cover frame transitive (γ.trans δ))⁻¹ = _ * _
        rw [displacement_trans cover invariant frame free transitive, mul_inv_rev]
        rfl

/-- For simply connected total space, equal lifted endpoints make the
original base paths homotopic rel endpoints. -/
theorem homotopic_of_equal_coverEndpoint [SimplyConnectedSpace E] {s t : S} (γ δ : Path s t)
    (a : CoverFiber p s) (h : coverEndpoint cover γ a = coverEndpoint cover δ a) :
    γ.Homotopic δ := by
  let θ := (coverLift cover δ a).cast rfl (congrArg Subtype.val h)
  have upstairs := SimplyConnectedSpace.paths_homotopic (coverLift cover γ a) θ
  have downstairs := upstairs.map (⟨p, cover.continuous⟩ : C(E,S))
  apply @Quotient.exact _ (Path.Homotopic.setoid s t) γ δ
  have hγ := Path.Homotopic.hpath_hext (p₁ := (coverLift cover γ a).map cover.continuous)
    (p₂ := γ) (projects_coverLift cover γ a)
  have hδ := Path.Homotopic.hpath_hext (p₁ := θ.map cover.continuous)
    (p₂ := δ) (projects_coverLift cover δ a)
  exact eq_of_heq (hγ.symm.trans ((heq_of_eq (Quotient.sound downstairs)).trans hδ))

instance deckFunctor_faithful [SimplyConnectedSpace E] :
    (deckFunctor cover invariant frame free transitive).Faithful where
  map_injective {s t} a b h := by
    induction a using Quotient.inductionOn with
    | h γ =>
      induction b using Quotient.inductionOn with
      | h δ =>
        change (displacement cover frame transitive γ)⁻¹ = (displacement cover frame transitive δ)⁻¹ at h
        apply Quotient.sound
        apply homotopic_of_equal_coverEndpoint cover γ δ (frame s.as)
        apply Subtype.ext
        rw [← displacement_spec cover frame transitive γ, ← displacement_spec cover frame transitive δ,
          inv_inj.mp h]

instance deckFunctor_full [PathConnectedSpace E] :
    (deckFunctor cover invariant frame free transitive).Full where
  map_surjective {s t} g := by
    let k : Γ := g
    let b := deckOnFiber invariant k⁻¹ (frame t.as)
    let η : Path (frame s.as).val b.val := PathConnectedSpace.somePath _ _
    let γ : Path s.as t.as := (η.map cover.continuous).cast (frame s.as).property.symm b.property.symm
    refine ⟨⟦γ⟧, ?_⟩
    change (displacement cover frame transitive γ)⁻¹ = k
    have last := coverEndpoint_of_lift cover γ (frame s.as) η (fun _ => rfl)
    rw [displacement_eq_of_lift cover frame free transitive γ k⁻¹ last, inv_inv]

instance deckFunctor_essSurj [Nonempty S] :
    (deckFunctor cover invariant frame free transitive).EssSurj where
  mem_essImage _ := ⟨.mk (Classical.arbitrary S), ⟨Iso.refl _⟩⟩

instance deckFunctor_isEquivalence [Nonempty S] [SimplyConnectedSpace E] :
    (deckFunctor cover invariant frame free transitive).IsEquivalence where

end NonlinearHodge.PaperGeometry.Suspension
