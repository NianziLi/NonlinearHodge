import ComplexFiberBundle.Geometry.FlatBundles.AlgebraicImageOfSubgroupClosure
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
Li–Sheng, G-harmonic metrics and Higgs bundles, Proposition 5.23(ii),
proof of `prop:flat_is_monodromy_associated`.

We apply the closed diagonal argument to the two maps ψ ∘ pr₁ and pr₂.
The classical product carries the Zariski topology inherited from the
scheme fiber product over Spec ℂ.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

namespace ComplexFiberBundle.Geometry.FlatBundles.AlgebraicGraph

/-- An open immersion over ℂ, allowing an identification of the
coefficient ring of the ambient scheme with ℂ. -/
def OpenOverComplex (Y : ComplexVariety) {P : Scheme.{0}} {R : CommRingCat.{0}}
    (π : P ⟶ Spec R) : Prop :=
  ∃ (e : CommRingCat.of ℂ ≅ R) (j : Y.scheme ⟶ P),
    IsOpenImmersion j ∧ Y.toBase = j ≫ π ≫ Spec.map e.hom

/-- The standard graded presentation of a quasi-projective complex
variety. It is open in Proj A, where A₀ is identified with ℂ and A is
 generated over A₀ by finitely many elements of degree one. -/
def IsQuasiProjective (Y : ComplexVariety) : Prop :=
  ∃ (A : CommRingCat.{0}) (𝒜 : ℕ → AddSubgroup A) (gr : GradedRing 𝒜),
    letI : GradedRing 𝒜 := gr
    (∃ (n : ℕ) (a : Fin n → A),
      (∀ k, a k ∈ 𝒜 1) ∧
      Subring.closure ((𝒜 0 : Set A) ∪ Set.range a) = ⊤) ∧
    OpenOverComplex Y (Proj.toSpecZero 𝒜)

private lemma separated_of_open {Y : ComplexVariety}
    {P : Scheme.{0}} {R : CommRingCat.{0}} {π : P ⟶ Spec R}
    [IsSeparated π] (h : OpenOverComplex Y π) : IsSeparated Y.toBase := by
  obtain ⟨e, j, hj, he⟩ := h
  haveI : IsOpenImmersion j := hj
  haveI : IsSeparated j := ⟨inferInstance⟩
  rw [he]
  infer_instance

/-- Separatedness follows from separatedness of Proj over its
degree-zero ring and stability under composition with an open immersion. -/
theorem IsQuasiProjective.separated {Y : ComplexVariety}
    (h : IsQuasiProjective Y) : IsSeparated Y.toBase := by
  rcases h with ⟨A, 𝒜, gr, _, ho⟩
  letI : GradedRing 𝒜 := gr
  exact separated_of_open (Y := Y) (π := Proj.toSpecZero 𝒜) ho

/-- The graph morphism into the scheme product over the common base. -/
def graphMorphism {X Y S : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S}
    (ψ : X ⟶ Y) (hψ : ψ ≫ q = p) : X ⟶ pullback p q :=
  pullback.lift (𝟙 X) ψ ((Category.id_comp p).trans hψ.symm)

/-- The separated graph instance in Mathlib realizes the graph as
the base change of the closed diagonal along (ψ ∘ pr₁, pr₂). -/
theorem graphMorphism_isClosedImmersion {X Y S : Scheme.{0}}
    {p : X ⟶ S} {q : Y ⟶ S} [IsSeparated q]
    (ψ : X ⟶ Y) (hψ : ψ ≫ q = p) :
    IsClosedImmersion (graphMorphism ψ hψ) := by
  subst p
  exact (inferInstance : IsClosedImmersion
    (pullback.lift (𝟙 X) ψ (Category.id_comp (ψ ≫ q))))

/-- Classical points of the product, with the induced Zariski topology,
following the convention of `ComplexVariety.Points`. -/
abbrev ProductPoints (X Y : ComplexVariety) :=
  let P : Scheme.{0} := pullback X.toBase Y.toBase
  {z : P // IsClosed ({z} : Set P)}

theorem graphEmbedding (X Y : ComplexVariety) (hY : IsQuasiProjective Y)
    (ψ : X.scheme ⟶ Y.scheme) (hψ : ψ ≫ Y.toBase = X.toBase) :
    IsClosedEmbedding (fun x : X.scheme => graphMorphism ψ hψ x) := by
  haveI : IsSeparated Y.toBase := hY.separated
  haveI : IsClosedImmersion (graphMorphism ψ hψ) :=
    graphMorphism_isClosedImmersion ψ hψ
  exact (graphMorphism ψ hψ).isClosedEmbedding

/-- The classical graph parametrization x ↦ (x, ψ(x)). A closed
immersion sends a closed point to a closed point. -/
def graphPoint (X Y : ComplexVariety) (hY : IsQuasiProjective Y)
    (ψ : X.scheme ⟶ Y.scheme) (hψ : ψ ≫ Y.toBase = X.toBase)
    (x : X.Points) : ProductPoints X Y :=
  ⟨graphMorphism ψ hψ x.val, by
    simpa only [Set.image_singleton] using
      (graphEmbedding X Y hY ψ hψ).isClosedMap _ x.property⟩

/-- The two coordinates of the graph parametrization. -/
theorem graphPoint_coordinates (X Y : ComplexVariety)
    (hY : IsQuasiProjective Y) (ψ : X.scheme ⟶ Y.scheme)
    (hψ : ψ ≫ Y.toBase = X.toBase) (x : X.Points) :
    pullback.fst X.toBase Y.toBase (graphPoint X Y hY ψ hψ x).val = x.val ∧
    pullback.snd X.toBase Y.toBase (graphPoint X Y hY ψ hψ x).val = ψ x.val := by
  have hfst : graphMorphism ψ hψ ≫ pullback.fst X.toBase Y.toBase =
      𝟙 X.scheme := by
    unfold graphMorphism
    rw [pullback.lift_fst]
  have hsnd : graphMorphism ψ hψ ≫ pullback.snd X.toBase Y.toBase = ψ := by
    unfold graphMorphism
    rw [pullback.lift_snd]
  exact ⟨congrArg (fun u : X.scheme ⟶ X.scheme => u x.val) hfst,
    congrArg (fun u : X.scheme ⟶ Y.scheme => u x.val) hsnd⟩

/-- The graph of an algebraic morphism of smooth quasi-projective
complex varieties is Zariski closed in their product. The argument
uses only quasi-projectivity of the target. -/
theorem isClosed_graph (X Y : ComplexVariety)
    (_smoothX : Smooth X.toBase) (_smoothY : Smooth Y.toBase)
    (_hX : IsQuasiProjective X) (hY : IsQuasiProjective Y)
    (ψ : X.scheme ⟶ Y.scheme) (hψ : ψ ≫ Y.toBase = X.toBase) :
    IsClosed (Set.range (graphPoint X Y hY ψ hψ)) := by
  let γ := fun x : X.scheme => graphMorphism ψ hψ x
  have hγ : IsClosedEmbedding γ := graphEmbedding X Y hY ψ hψ
  -- Restrict the scheme graph to the classical points of the product.
  have hrange : Set.range (graphPoint X Y hY ψ hψ) =
      (fun z : ProductPoints X Y => z.val) ⁻¹' Set.range γ := by
    apply Set.ext
    intro z
    change (∃ x : X.Points, graphPoint X Y hY ψ hψ x = z) ↔
      ∃ x : X.scheme, γ x = z.val
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, rfl⟩
    · rintro ⟨x, hx⟩
      have he : γ ⁻¹' {z.val} =
          ({x} : Set X.scheme) := by
        apply Set.ext
        intro t
        change γ t = z.val ↔ t = x
        exact ⟨fun ht => hγ.injective (ht.trans hx.symm),
          fun ht => (congrArg γ ht).trans hx⟩
      have hclosed : IsClosed ({x} : Set X.scheme) := by
        rw [← he]
        exact z.property.preimage hγ.continuous
      exact ⟨⟨x, hclosed⟩, Subtype.ext hx⟩
  rw [hrange]
  exact hγ.isClosed_range.preimage continuous_subtype_val

end ComplexFiberBundle.Geometry.FlatBundles.AlgebraicGraph

end
