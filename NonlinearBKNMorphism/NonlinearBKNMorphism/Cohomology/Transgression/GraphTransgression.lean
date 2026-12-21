import NonlinearBKNMorphism.Cohomology.Transgression.GlobalTransgression

/-!
# The degree of the graph, Proposition 6.14

The differential of the actual graph in the ambient product pulls
the two summands of the product form back to the same form. This
identity determines both fiber integrals and hence the degree. There
is no connectedness condition on the fibers.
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

variable {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace Z] [ChartedSpace W Z]
    (u : X → Z) (ωX : Subfibrations.TwoForm W Z)

section Graph

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [MeasurableSpace B]
    [MeasurableSpace V] [MeasurableSpace X] [BorelSpace V]

/-- Pull the product form back by the graph in the product manifold.
For a map over S the same differential computes the restriction to
the fiber product. -/
def graphInput : Subfibrations.TwoForm (B × V) X :=
  fun x =>
    let d : (B × V) →L[ℝ] (B × V) × W :=
      mfderiv 𝓘(ℝ,B × V) ((𝓘(ℝ,B × V)).prod 𝓘(ℝ,W)) (fun y => (y,u y)) x
    (((val (Subfibrations.pullTwo (B × V) u ωX) x).compContinuousLinearMap
        (ContinuousLinearMap.fst ℝ (B × V) W)) +
      (val ωX (u x)).compContinuousLinearMap (ContinuousLinearMap.snd ℝ (B × V) W)
    ).compContinuousLinearMap d

variable {u}

theorem graphInput_eq (hu : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,W) ∞ u) :
    graphInput u ωX = (2 : ℝ) • Subfibrations.pullTwo (B × V) u ωX := by
  funext x
  have h := mfderiv_prodMk (mdifferentiableAt_id (I := 𝓘(ℝ,B × V)) (x := x))
    (hu.mdifferentiable (by simp) x)
  rw [mfderiv_id] at h
  have hd : (mfderiv 𝓘(ℝ,B × V) ((𝓘(ℝ,B × V)).prod 𝓘(ℝ,W)) (fun y => (y,u y)) x :
      (B × V) →L[ℝ] (B × V) × W) = (ContinuousLinearMap.id ℝ (B × V)).prod (D (B × V) W u x) := h
  rw [graphInput,hd,Pi.smul_apply,two_smul]
  rfl

end Graph

variable {u ωX}

theorem graph_transgressed_form (hu : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,W) ∞ u)
    (hωX : Subfibrations.SmoothTwo ωX) (ζ₁ ζ₂ : Subfibrations.TwoForm B S) :
    A.corrected (graphInput u ωX) (ζ₁ + ζ₂) =
      (2:ℝ)^k • (A.corrected (Subfibrations.pullTwo (B × V) u ωX) ζ₁ +
        A.corrected (Subfibrations.pullTwo (B × V) u ωX) ζ₂) := by
  rw [graphInput_eq ωX hu]
  exact A.corrected_double (hωX.pull hu) _ _

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [CompactSpace S]
    {Ω : Subfibrations.TwoForm B S} (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

/-- Proposition 6.14 with the geometric pushforward and the exterior
degree of the given Hermitian metric. -/
theorem graph_transgressed_degree (hn : 0 < Module.finrank ℂ B)
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (hu : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,W) ∞ u)
    (hωX : Subfibrations.SmoothTwo ωX) {ζ₁ ζ₂ : Subfibrations.TwoForm B S}
    (h₁ : Subfibrations.SmoothTwo ζ₁) (h₂ : Subfibrations.SmoothTwo ζ₂) :
    A.transgressedDegree hΩ (graphInput u ωX) (ζ₁ + ζ₂) =
      2^k * (A.transgressedDegree hΩ (Subfibrations.pullTwo (B × V) u ωX) ζ₁ +
        A.transgressedDegree hΩ (Subfibrations.pullTwo (B × V) u ωX) ζ₂) := by
  rw [graphInput_eq ωX hu]
  exact A.degree_double hΩ hn hf (hωX.pull hu) h₁ h₂

end NonlinearBKNMorphism.Bochner.FiberAtlas

