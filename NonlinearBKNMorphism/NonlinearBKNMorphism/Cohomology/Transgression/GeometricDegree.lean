import NonlinearBKNMorphism.Cohomology.Transgression.CanonicalPushforward
import NonlinearBKNMorphism.Cohomology.Transgression.NormalizedDegree
import NonlinearBKNMorphism.Cohomology.Transgression.MeanTransgression

/-!
# The degree of a map over a compact semi-Kähler base

The degree and the mean below depend only on differential forms and
smooth maps. All auxiliary choices of bases, charts and measures are
internal to the proofs. The vertical top power fixes the orientation.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.FiberAtlas

open MeasureTheory Set Filter Coupling.Global SubmersionAtlas
open scoped Topology ContDiff Manifold

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    [MeasurableSpace B] [MeasurableSpace V] [BorelSpace V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [MeasurableSpace X]
    [TopologicalSpace S] [ChartedSpace B S] {k l : ℕ}
    {f : X → S} {O : Subfibrations.TwoForm (B × V) X}
    [BorelSpace B] [BorelSpace X] [T2Space X] [CompactSpace X]
    [IsManifold 𝓘(ℝ,B × V) ∞ X] [T2Space S] [CompactSpace S] [IsManifold 𝓘(ℝ,B) ∞ S]
    (hk : Module.finrank ℝ V = 2*k)
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (onto : ∀ x, Function.Surjective (D (B × V) B f x))
    (hO : Subfibrations.SmoothTwo O)
    (hv : ∀ x (v : Fin (2*k) → B × V), LinearIndependent ℝ v →
      (∀ i, D (B × V) B f x (v i) = 0) → exteriorPower k (val O x) v ≠ 0)

section Mean

variable {α : Subfibrations.TwoForm (B × V) X} (hα : Subfibrations.SmoothTwo α)

/-- The mean form obtained by taking the ratio of the two fiber powers. -/
def geometricMean : Subfibrations.TwoForm B S :=
  let p := powers hk hf onto hO hv hα
  fun s => (p.1 s)⁻¹ • p.2 s

theorem geometricMean_eq {e : Module.Basis (Fin (2*k)) ℝ V} (A : FiberAtlas f e O) :
    geometricMean hk hf onto hO hv hα = A.meanForm α := by
  unfold geometricMean
  rw [powers_eq hk hf onto hO hv hα A]
  rfl

/-- Subtract the volume-weighted base term in Definition 5.30. -/
def geometricCorrection (ζ : Subfibrations.TwoForm B S) : Subfibrations.TwoForm B S :=
  let p := powers hk hf onto hO hv hα
  fun s => p.2 s - p.1 s • ζ s

theorem geometricCorrection_eq (ζ : Subfibrations.TwoForm B S)
    {e : Module.Basis (Fin (2*k)) ℝ V} (A : FiberAtlas f e O) :
    geometricCorrection hk hf onto hO hv hα ζ = A.corrected α ζ := by
  unfold geometricCorrection
  rw [powers_eq hk hf onto hO hv hα A]
  rfl

/-- Subtracting a base form changes the raw transgression by the actual
volume of each fiber times that form. The input need not be closed. -/
theorem geometric_projection {ζ : Subfibrations.TwoForm B S}
    (hζ : Subfibrations.SmoothTwo ζ) :
    (powers hk hf onto hO hv (smooth_corrected_input hf hα hζ)).2 =
      geometricCorrection hk hf onto hO hv hα ζ := by
  obtain ⟨A⟩ := exists_atlas hf onto hO hv (Module.finBasisOfFinrankEq ℝ V hk)
  rw [powers_eq hk hf onto hO hv _ A, geometricCorrection_eq hk hf onto hO hv hα ζ A]
  exact A.raw_sub_pull hf hα hζ

end Mean

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] {Ω : Subfibrations.TwoForm B S}
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (hn : 0 < Module.finrank ℂ B) (hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1))

include hn

section Pullback

variable {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace Z] [ChartedSpace W Z] {u : X → Z}
    (hu : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,W) ∞ u)

include hd in
/-- Lemma 5.31. Only equality of the two corrected classes after
pullback by the given map is used. -/
theorem geometric_degree_of_pull_classes {g : Z → S}
    (hg : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,B) ∞ g)
    (ho : ∀ x, Function.Surjective (D (B × V) B (g ∘ u) x))
    (hvert : ∀ x (v : Fin (2*k) → B × V), LinearIndependent ℝ v →
      (∀ i, D (B × V) B (g ∘ u) x (v i) = 0) → exteriorPower k (val O x) v ≠ 0)
    {ω₁ ω₂ : Subfibrations.TwoForm W Z} {ζ η : Subfibrations.TwoForm B S}
    (h₁ : Subfibrations.SmoothTwo ω₁) (h₂ : Subfibrations.SmoothTwo ω₂)
    (hζ : Subfibrations.SmoothTwo ζ) (hη : Subfibrations.SmoothTwo η)
    (d₁ : Subfibrations.ClosedTwo (ω₁ - Subfibrations.pullTwo W g ζ))
    (d₂ : Subfibrations.ClosedTwo (ω₂ - Subfibrations.pullTwo W g η))
    (hc : ExactTwo (Subfibrations.pullTwo (B × V) u (ω₁ - Subfibrations.pullTwo W g ζ) -
      Subfibrations.pullTwo (B × V) u (ω₂ - Subfibrations.pullTwo W g η))) :
    geometricDegree hk (hg.comp hu) ho hO hvert hΩ (h₁.pull hu) ζ =
    geometricDegree hk (hg.comp hu) ho hO hvert hΩ (h₂.pull hu) η := by
  obtain ⟨A⟩ := exists_atlas (hg.comp hu) ho hO hvert (Module.finBasisOfFinrankEq ℝ V hk)
  rw [geometricDegree_eq _ _ _ _ _ _ _ _ A, geometricDegree_eq _ _ _ _ _ _ _ _ A]
  exact degree_of_pull_classes hΩ hn hd hζ hη hu hg A h₁ h₂ d₁ d₂ hc

variable {ωX : Subfibrations.TwoForm W Z} (hωX : Subfibrations.SmoothTwo ωX)

include hu hωX

omit hn [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [MeasurableSpace B]
    [MeasurableSpace V] [MeasurableSpace X] [BorelSpace V]
    [BorelSpace B] [BorelSpace X] [T2Space X] [CompactSpace X]
    [IsManifold 𝓘(ℝ,B × V) ∞ X] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [FiniteDimensional ℂ B] in
theorem graphInput_smooth : Subfibrations.SmoothTwo (graphInput (B := B) (V := V) u ωX) := by
  rw [graphInput_eq ωX hu]
  exact fun p U ho hp => ((hωX.pull hu) p U ho hp).const_smul (2:ℝ)

omit hn [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] in
/-- The graph identity of Proposition 6.14 holds before integration on the base. -/
theorem geometric_graph_form (ζ₁ ζ₂ : Subfibrations.TwoForm B S) :
    geometricCorrection hk hf onto hO hv (graphInput_smooth hu hωX) (ζ₁ + ζ₂) =
      (2:ℝ)^k • (geometricCorrection hk hf onto hO hv (hωX.pull hu) ζ₁ +
        geometricCorrection hk hf onto hO hv (hωX.pull hu) ζ₂) := by
  obtain ⟨A⟩ := exists_atlas hf onto hO hv (Module.finBasisOfFinrankEq ℝ V hk)
  rw [geometricCorrection_eq _ _ _ _ _ _ _ A, geometricCorrection_eq _ _ _ _ _ _ _ A,
    geometricCorrection_eq _ _ _ _ _ _ _ A]
  exact A.graph_transgressed_form hu hωX ζ₁ ζ₂

/-- Proposition 6.14. The graph degree is computed with the actual
differential of the graph into the product. -/
theorem geometric_graph_degree {ζ₁ ζ₂ : Subfibrations.TwoForm B S}
    (h₁ : Subfibrations.SmoothTwo ζ₁) (h₂ : Subfibrations.SmoothTwo ζ₂) :
    geometricDegree hk hf onto hO hv hΩ (graphInput_smooth hu hωX) (ζ₁ + ζ₂) =
      2^k * (geometricDegree hk hf onto hO hv hΩ (hωX.pull hu) ζ₁ +
        geometricDegree hk hf onto hO hv hΩ (hωX.pull hu) ζ₂) := by
  obtain ⟨A⟩ := exists_atlas hf onto hO hv (Module.finBasisOfFinrankEq ℝ V hk)
  rw [geometricDegree_eq _ _ _ _ _ _ _ _ A, geometricDegree_eq _ _ _ _ _ _ _ _ A,
    geometricDegree_eq _ _ _ _ _ _ _ _ A]
  exact A.graph_transgressed_degree hΩ hn hf hu hωX h₁ h₂

/-- Remark 6.15. This identity also permits nonconstant fiber volume. -/
theorem geometric_graph_mean (surj : Function.Surjective f)
    (hvert : ∀ x (v : Fin (2*k) → B × V), LinearIndependent ℝ v →
      (∀ i, D (B × V) B f x (v i) = 0) →
        exteriorPower k (val (Subfibrations.pullTwo (B × V) u ωX) x) v ≠ 0)
    (ζ : Subfibrations.TwoForm B S) :
    geometricDegree hk hf onto (hωX.pull hu) hvert hΩ (graphInput_smooth hu hωX)
        (geometricMean hk hf onto (hωX.pull hu) hvert (hωX.pull hu) + ζ) =
      2^k * geometricDegree hk hf onto (hωX.pull hu) hvert hΩ (hωX.pull hu) ζ := by
  obtain ⟨A⟩ := exists_atlas hf onto (hωX.pull hu) hvert (Module.finBasisOfFinrankEq ℝ V hk)
  rw [geometricMean_eq _ _ _ _ _ _ A, geometricDegree_eq _ _ _ _ _ _ _ _ A,
    geometricDegree_eq _ _ _ _ _ _ _ _ A]
  exact A.graph_mean_degree surj hu hωX hΩ hn ζ

end Pullback

include hd in
/-- Second assertion of Lemma 5.31. The difference of the two ambient
classes comes from the base, witnessed by a closed representative ξ. -/
theorem geometric_degree_mean_eq [ConnectedSpace S] {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    [TopologicalSpace Z] [ChartedSpace (B × W) Z] [MeasurableSpace Z]
    [BorelSpace Z] [T2Space Z] [CompactSpace Z] [IsManifold 𝓘(ℝ,B × W) ∞ Z]
    {m : ℕ} (hm : Module.finrank ℝ W = 2*m)
    {g : Z → S} {u : X → Z}
    {α β : Subfibrations.TwoForm (B × W) Z} {ξ : Subfibrations.TwoForm B S}
    (hg : ContMDiff 𝓘(ℝ,B × W) 𝓘(ℝ,B) ∞ g) (surj : Function.Surjective g)
    (hu : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B × W) ∞ u)
    (hα : Subfibrations.SmoothTwo α) (cα : Subfibrations.ClosedTwo α)
    (hβ : Subfibrations.SmoothTwo β) (cβ : Subfibrations.ClosedTwo β)
    (hξ : Subfibrations.SmoothTwo ξ) (cξ : Subfibrations.ClosedTwo ξ)
    (og : ∀ z, Function.Surjective (D (B × W) B g z))
    (vg : ∀ z (v : Fin (2*m) → B × W), LinearIndependent ℝ v →
      (∀ i, D (B × W) B g z (v i) = 0) → exteriorPower m (val α z) v ≠ 0)
    (ho : ∀ x, Function.Surjective (D (B × V) B (g ∘ u) x))
    (hvert : ∀ x (v : Fin (2*k) → B × V), LinearIndependent ℝ v →
      (∀ i, D (B × V) B (g ∘ u) x (v i) = 0) → exteriorPower k (val O x) v ≠ 0)
    (he : ExactTwo ((α - Subfibrations.pullTwo (B × W) g ξ) - β)) :
    geometricDegree hk (hg.comp hu) ho hO hvert hΩ (hα.pull hu)
      (geometricMean hm hg og hα vg hα) =
    geometricDegree hk (hg.comp hu) ho hO hvert hΩ (hβ.pull hu)
      (geometricMean hm hg og hα vg hβ) := by
  obtain ⟨A⟩ := exists_atlas (hg.comp hu) ho hO hvert (Module.finBasisOfFinrankEq ℝ V hk)
  obtain ⟨G⟩ := exists_atlas hg og hα vg (Module.finBasisOfFinrankEq ℝ W hm)
  rw [geometricMean_eq _ _ _ _ _ _ G, geometricMean_eq _ _ _ _ _ _ G,
    geometricDegree_eq _ _ _ _ _ _ _ _ A, geometricDegree_eq _ _ _ _ _ _ _ _ A]
  exact degree_mean_eq hΩ hn hd G A hg surj hu hα cα hβ cβ hξ cξ he

end NonlinearBKNMorphism.Bochner.FiberAtlas

