import NonlinearBKNMorphism.Geometry.Correspondence.FiberIntegral
import NonlinearBKNMorphism.Geometry.Graphs.Unitary
import NonlinearBKNMorphism.Geometry.Correspondence.Primitives

/-!
# Correspondence for morphisms

The graph is built from a smooth map over the common base, with the
manifold derivative of that map. In the degree and anomaly identities
we work with the supplied unitary frame data. The flat-to-Higgs direction
may use a different, adapted frame on the same graph.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

namespace GraphChart
variable {F : SmoothMorphism P Q} {I : TotalJ P} {E : X → Type*} {n : ℕ}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  (C : GraphChart F I E n) (K : TotalJ Q) (θ : HiggsTensor P) (η : HiggsTensor Q)
  (H : Horizontal P) (G : Horizontal Q)

open MeasureTheory Coupling Transgression

variable [∀ x, (C.tangent x).HasOrthogonalProjection]
  {L T : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
  [∀ x, AddCommGroup (T x)] [∀ x, Module ℝ (T x)]
  (d : (x : X) → Fin n → Direction (E x) (L x))
  (R : (x : X) → Fin n → LiftPair (E x) (T x)) (ζ : X → Fin n → ℝ)
  [MeasurableSpace X] (μ : Measure X)

/-- D′ and D″, viewed in the orthogonal representative of the graph quotient. -/
abbrev operators := Frame.normal (C.coeff K θ η H G) C.tangent

/-- Definition 6.9. The argument ζ is the sum of the two basic corrections. -/
def degree : ℝ := Frame.combinedDegree (C.coeff K θ η H G) C.tangent R ζ μ

def phi : ℝ := ∫ x, Frame.anomaly (C.coeff K θ η H G) C.tangent x ∂μ

variable [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure]

/-- Theorem 6.10(i) for the graph in compatible unitary frames. -/
theorem morphism_degree (metric : GraphMetric P Q I) (unitary : C.IsUnitaryFor metric)
    (hf : F.FiberwiseHolomorphic) (hn : 0 < n)
    (h : Frame.Compatible (C.coeff K θ η H G) d) (m : Frame.Minimal d R ζ)
    (flat : ∀ x i, (d x i).curvature = 0)
    (hp : Continuous (Frame.prime (C.operators K θ η H G)))
    (hq : Continuous (Frame.doublePrime (C.operators K θ η H G))) :
    (∀ _x : X, Module.finrank ℝ B + Module.finrank ℝ V = 2 * n) ∧
    ((∫ x, Frame.prime (C.operators K θ η H G) x ∂μ) -
      (∫ x, Frame.doublePrime (C.operators K θ η H G) x ∂μ) = n * C.degree K θ η H G R ζ μ) ∧
    (F.IsFlat H G → C.degree K θ η H G R ζ μ = 0) ∧
    (F.IsHiggs I K θ η → 0 ≤ C.degree K θ η H G R ζ μ ∧
      (F.IsFlat H G ↔ C.degree K θ η H G R ζ μ = 0)) := by
  refine ⟨fun x => C.real_dimension ⟨metric, unitary⟩ x, ?_⟩
  rw [C.flat_iff K θ η H G hf, C.higgs_iff K θ η H G hf]
  exact Frame.compact_degree _ C.tangent d R ζ μ hn h m flat hp hq

variable [FiniteDimensional ℝ B]

/-- The signed integral identity of Theorem 6.10(ii), using a chart
decomposition of the exact top form on the compact source. -/
theorem morphism_anomaly (hf : F.FiberwiseHolomorphic)
    (h : Frame.Compatible (C.coeff K θ η H G) d)
    (hc : Continuous (Frame.conjugate (C.operators K θ η H G)))
    (he : Continuous (Frame.energy (C.operators K θ η H G)))
    (ha : Continuous (Frame.anomaly (C.coeff K θ η H G) C.tangent))
    (hd : Continuous (Frame.divergence (C.coeff K θ η H G) d))
    [MeasurableSpace (B × V)] [BorelSpace (B × V)] (da : Measure (B × V))
    [Measure.IsAddHaarMeasure da] {atlas : Bochner.VolumeAtlas μ da}
    {balanced : Bochner.Balanced atlas n} (α : Bochner.Primitive balanced)
    (hα : RealizesAlpha (C.coeff K θ η H G) d α) :
    ((∫ x, Frame.conjugate (C.operators K θ η H G) x ∂μ) -
      (∫ x, Frame.energy (C.operators K θ η H G) x ∂μ) = -C.phi K θ η H G μ) ∧
    (F.IsHiggs I K θ η → C.phi K θ η H G μ = 0) ∧
    (F.IsFlat H G → (F.IsHiggs I K θ η ↔ C.phi K θ η H G μ = 0)) := by
  rw [C.flat_iff K θ η H G hf, C.higgs_iff K θ η H G hf]
  exact Frame.compact_anomaly _ C.tangent d μ h hc he ha hd
    (Bochner.localized_stokes μ da (alpha_localized _ d α hα)).2

variable [MeasurableSpace B] [BorelSpace B] {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [MeasurableSpace S] [OpensMeasurableSpace S] [CompactSpace S]
    (σ : Measure S) [σ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts σ]
    (ν : (s : S) → Measure {x // P.f x = s})
    [∀ s, (ν s).IsOpenPosMeasure] [∀ s, IsFiniteMeasureOnCompacts (ν s)]
    (e : (x : X) → E x ≃ₗᵢ[ℂ] M) {k : ℕ}
    (Vary : ∀ s i, VariationPair k (ν s)
      (inFrame (C.operators K θ η H G) e P.f s i))

/-- Theorem 6.10(ii), flat implies Higgs via Theorem 5.35. Here C uses
a frame adapted to the projection, with vertical directions contributing
zero normal derivatives. Compact fibers follow from compactness of X. -/
theorem flat_to_higgs (hf : F.FiberwiseHolomorphic)
    (hc : Continuous (fiberConjugate (C.operators K θ η H G) e P.f ν))
    (hy : ∀ s i, Continuous (fun x =>
      (inFrame (C.operators K θ η H G) e P.f s i x).conjugateEnergy))
    (da : Measure B) [Measure.IsAddHaarMeasure da] {atlas : Bochner.VolumeAtlas σ da}
    {balanced : Bochner.Balanced atlas n} (β : Bochner.Primitive balanced)
    (hβ : RealizesBeta Vary β) :
    F.IsFlat H G → F.IsHiggs I K θ η := by
  let _ : ∀ s, CompactSpace {x // P.f x = s} := fun s =>
    isCompact_iff_compactSpace.mp (isClosed_eq P.smooth.continuous
      (continuous_const (y := s))).isCompact
  rw [C.flat_iff K θ η H G hf, C.higgs_iff K θ η H G hf]
  exact flat_implies_higgs _ e P.f ν Vary σ hc hy (Bochner.localized_stokes σ da (beta_localized Vary β hβ)).2

end GraphChart
end
end NonlinearBKNMorphism.Graphs
