import NonlinearBKNMorphism.Cohomology.Transgression.DegreeCohomology
import NonlinearBKNMorphism.Cohomology.Transgression.NormalizedClass
import NonlinearBKNMorphism.Cohomology.Transgression.GraphTransgression

/-!
# The normalized degree and the graph formula

On the ambient compact fibration the reference two-form determines
the orientation and the denominator. No class-level pushforward is
assumed. The same geometric transgression computes the graph degree
for the mean-zero choice of the first correction.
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
    {e : Module.Basis (Fin (2*k)) ℝ V}
    (A : FiberAtlas f e O)

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    {Ω : Subfibrations.TwoForm B S} (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (hn : 0 < Module.finrank ℂ B) (hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1))

variable [ConnectedSpace S]

include hn hd in
/-- Second assertion of Lemma 5.31. The difference of the two ambient
classes comes from the base, witnessed by a closed representative ξ. -/
theorem degree_mean_eq {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    [TopologicalSpace Z] [ChartedSpace (B × W) Z] [MeasurableSpace Z]
    {m : ℕ} {e' : Module.Basis (Fin (2*m)) ℝ W}
    {g : Z → S} {u : X → Z}
    {α β : Subfibrations.TwoForm (B × W) Z} {ξ : Subfibrations.TwoForm B S}
    (G : FiberAtlas g e' α) (P : FiberAtlas (g ∘ u) e O)
    (hg : ContMDiff 𝓘(ℝ,B × W) 𝓘(ℝ,B) ∞ g) (surj : Function.Surjective g)
    (hu : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B × W) ∞ u)
    (hα : Subfibrations.SmoothTwo α) (cα : Subfibrations.ClosedTwo α)
    (hβ : Subfibrations.SmoothTwo β) (cβ : Subfibrations.ClosedTwo β)
    (hξ : Subfibrations.SmoothTwo ξ) (cξ : Subfibrations.ClosedTwo ξ)
    (he : ExactTwo ((α - Subfibrations.pullTwo (B × W) g ξ) - β)) :
    P.transgressedDegree hΩ (Subfibrations.pullTwo (B × V) u α) (G.meanForm α) =
    P.transgressedDegree hΩ (Subfibrations.pullTwo (B × V) u β) (G.meanForm β) := by
  have hv : ∀ s, G.volume α s ≠ 0 := fun s => (G.volume_pos surj s).ne'
  have hc := G.normalized_class hg hα cα hβ cβ hξ cξ he hv
  apply degree_of_pull_classes hΩ hn hd (G.meanForm_smooth hg hα cα)
    (G.meanForm_smooth hg hβ cβ) hu hg P hα hβ
    (G.normalized_closed hg hα cα) (G.normalized_closed hg hβ cβ)
  exact hc.pull hu

include hn in
omit [ConnectedSpace S] [T2Space S] [CompactSpace S] in
theorem degree_mean_zero (hv : ∀ s, A.volume O s ≠ 0) :
    A.transgressedDegree hΩ O (A.meanForm O) = 0 := by
  rw [transgressedDegree,A.corrected_mean O hv]
  rw [twoDegree_eq_integral Ω hΩ hn]
  have hz (s : S) (a b : B) :
      val (0 : Subfibrations.TwoForm B S) s ![a,b] = 0 := rfl
  simp only [contraction,hz,Finset.sum_const_zero,zero_div,integral_zero]

include hn in
omit [T2Space S] in
/-- The mean-zero correction in Remark 6.15 cancels the first summand. -/
theorem graph_degree_mean {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace Z] [ChartedSpace W Z]
    {u : X → Z} {ωX : Subfibrations.TwoForm W Z} {ζ : Subfibrations.TwoForm B S}
    (P : FiberAtlas f e (Subfibrations.pullTwo (B × V) u ωX))
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f) (surj : Function.Surjective f)
    (hu : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,W) ∞ u)
    (hω : Subfibrations.SmoothTwo ωX) (cω : Subfibrations.ClosedTwo ωX)
    (hζ : Subfibrations.SmoothTwo ζ) :
    P.transgressedDegree hΩ (graphInput u ωX)
        (P.meanForm (Subfibrations.pullTwo (B × V) u ωX) + ζ) =
      2^k * P.transgressedDegree hΩ (Subfibrations.pullTwo (B × V) u ωX) ζ := by
  rw [P.graph_transgressed_degree hΩ hn hf hu hω
      (P.meanForm_smooth hf (hω.pull hu) (cω.pull hu)) hζ,
    P.degree_mean_zero hΩ hn (fun s => (P.volume_pos surj s).ne'), zero_add]

end NonlinearBKNMorphism.Bochner.FiberAtlas

