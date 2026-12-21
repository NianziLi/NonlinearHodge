import NonlinearBKNMorphism.Geometry.Correspondence.GraphPullback
import NonlinearBKNMorphism.Geometry.Graphs.BaseDirections
import NonlinearBKNMorphism.Geometry.Graphs.UnitaryFrame
import NonlinearBKNMorphism.Cohomology.Transgression.LocalBeta

/-!
# Correspondence with the graph frame constructed from the metrics

We compute the degree in a unitary frame of the whole source. For the
transgression it suffices to use horizontal lifts of the base basis.
The same vertical model is used in both computations. No orthogonal
projection or pointwise trivialization has to be supplied.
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

open MeasureTheory Coupling Transgression


namespace SmoothMorphism

variable {I : TotalJ P} (K : TotalJ Q) (θ : HiggsTensor P) (η : HiggsTensor Q)
    (H : Horizontal P) (G : Horizontal Q) (metric : GraphMetric P Q I)
    (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)
    {a : ℕ} (b : S → Module.Basis (Fin a) ℂ B)
    [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    {σ : Measure S} {da : Measure B} [Measure.IsAddHaarMeasure da]
    {atlas : Bochner.VolumeAtlas σ da} {g : Bochner.Balanced atlas a}
    {ν : (s : S) → Measure {x // P.f x = s}}
    [∀ s, (ν s).IsOpenPosMeasure] [∀ s, IsFiniteMeasureOnCompacts (ν s)]
    {N : Type*} [LieRing N] [LieAlgebra ℂ N] [Module ℝ N]

/-- The operators along the base directions, with the actual graph
normal projection expressed in a single Euclidean model. -/
abbrev baseOperators :=
  inFrame ((F.unitaryChart metric hf).onBase K θ η H G b) (F.pairEquiv H G) P.f

/-- The flat-to-Higgs implication in Theorem 6.10(ii) using the local
parallel transport data of Theorem 5.35. No continuity of a fiber
integral, global flow on the base, or choice of adapted graph chart
is required. -/
theorem flat_to_higgs_in_base {β : Bochner.Primitive g}
    (T : BetaCharts V N (Module.finrank ℝ V / 2) ν
      (F.baseOperators K θ η H G metric hf b) β) (hT : T.Harmonic) :
    F.IsFlat H G → F.IsHiggs I K θ η := by
  let _ : ∀ s, CompactSpace {x // P.f x = s} := fun s =>
    isCompact_iff_compactSpace.mp (isClosed_eq P.smooth.continuous
      (continuous_const (y := s))).isCompact
  intro h
  apply (F.unitaryChart metric hf).higgs_of_onBase K θ η H G b hf
  exact flat_implies_higgs_in_charts T hT ((F.unitaryChart metric hf).flat_onBase K θ η H G b hf h)

variable (ω₁ : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
    (ω₂ : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ)
    (ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ)
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- The pullback degree of a given map, independent of the proof of
fiberwise holomorphicity by proof irrelevance. -/
def metricDegree : ℝ :=
  (F.unitaryChart metric hf).pullbackDegree K θ η H G ω₁ ω₂ ζ₁ ζ₂ μ

/-- The source and target forms have the prescribed restrictions. The
orthogonality tests involve only the two symplectic horizontal lifts.
Unitarity of the chosen graph coordinates follows from the metrics. -/
structure ProductRestrictions : Prop where
  first_alt : ∀ x, (ω₁ x).IsAlt
  second_alt : ∀ z, (ω₂ z).IsAlt
  first_res : ∀ x (a b : verticalSpace B V P.f x),
    ω₁ x a.val b.val = ((metric.first x).form a b).im
  second_res : ∀ z (a b : verticalSpace B W Q.f z),
    ω₂ z a.val b.val = ((metric.second z).form a b).im
  first_orth : ∀ x i v, GraphChart.ambientForm ω₁ ω₂ F x ((F.unitaryChart metric hf).liftFirst K θ η H G x i)
    ((F.unitaryChart metric hf).verticalInclusion x v) = 0
  second_orth : ∀ x i v, GraphChart.ambientForm ω₁ ω₂ F x ((F.unitaryChart metric hf).liftSecond K θ η H G x i)
    ((F.unitaryChart metric hf).verticalInclusion x v) = 0

omit [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    [MeasurableSpace S] [OpensMeasurableSpace S] [MeasurableSpace B] [BorelSpace B]
    [FiniteDimensional ℝ B] in
theorem ProductRestrictions.forms
    (r : F.ProductRestrictions K θ η H G metric hf ω₁ ω₂) :
    (F.unitaryChart metric hf).ProductForms K θ η H G ω₁ ω₂ metric :=
  ⟨F.unitaryChart_isUnitaryFor metric hf, r.first_alt, r.second_alt,
    r.first_res, r.second_res, r.first_orth, r.second_orth⟩

/-- Conditions on the two forms and the comoment along the graph in
the generated frame. Integrability is only imposed on scalar traces. -/
structure DegreeHypotheses (L : X → Type*) [∀ x, LieRing (L x)]
    [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)] where
  restrictions : F.ProductRestrictions K θ η H G metric hf ω₁ ω₂
  first : Integrable ((F.unitaryChart metric hf).firstTrace ω₁) μ
  second : Integrable ((F.unitaryChart metric hf).secondTrace ω₂) μ
  basic : Integrable ((F.unitaryChart metric hf).basicTrace ζ₁ ζ₂) μ
  tangent : Integrable ((F.unitaryChart metric hf).tangentialTrace K θ η H G) μ
  d : (x : X) → Fin (sourceDim B V) → Direction (F.HilbertPair x) (L x)
  compatible : Frame.Compatible ((F.unitaryChart metric hf).coeff K θ η H G) d
  minimal : Frame.Minimal d ((F.unitaryChart metric hf).productPair K θ η H G ω₁ ω₂
      (ProductRestrictions.forms K θ η H G metric F hf ω₁ ω₂ restrictions))
    ((F.unitaryChart metric hf).basicSum ζ₁ ζ₂)
  curvature : ∀ x i, (d x i).curvature = 0
  hp : Continuous (Frame.prime ((F.unitaryChart metric hf).operators K θ η H G))
  hq : Continuous (Frame.doublePrime ((F.unitaryChart metric hf).operators K θ η H G))

variable {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)]

omit [MeasurableSpace S] [OpensMeasurableSpace S] [MeasurableSpace B] [BorelSpace B]
    [FiniteDimensional ℝ B] in
/-- The degree criterion does not use the transgressed primitive. -/
theorem metric_degree_criterion (hn : 0 < sourceDim B V)
    (D : F.DegreeHypotheses K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ L) :
    (F.IsFlat H G → F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ = 0) ∧
    (F.IsHiggs I K θ η → 0 ≤ F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ ∧
      (F.IsFlat H G ↔ F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ = 0)) :=
  ((F.unitaryChart metric hf).morphism_degree_pullback K θ η H G ω₁ ω₂
    (ProductRestrictions.forms K θ η H G metric F hf ω₁ ω₂ D.restrictions) ζ₁ ζ₂ μ
    (ha := D.first) (hd := D.second) (hz := D.basic) (ht := D.tangent)
    (d := D.d) hf hn D.compatible D.minimal D.curvature D.hp D.hq).2

/-- The two implications of Theorem 1.12 with the metric degree. -/
theorem metric_correspondence (hn : 0 < sourceDim B V)
    (D : F.DegreeHypotheses K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ L)
    {β : Bochner.Primitive g}
    (T : BetaCharts V N (Module.finrank ℝ V / 2) ν
      (F.baseOperators K θ η H G metric hf b) β) (hT : T.Harmonic) :
    (F.IsFlat H G → F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ = 0 ∧
      F.IsHiggs I K θ η) ∧
    (F.IsHiggs I K θ η → 0 ≤ F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ ∧
      (F.IsFlat H G ↔ F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ = 0)) := by
  have h := F.metric_degree_criterion K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ hn D
  exact ⟨fun hF => ⟨h.1 hF, F.flat_to_higgs_in_base K θ η H G metric hf b T hT hF⟩, h.2⟩

/-- The target condition uses the metric degree of the given Higgs
morphism. Fiberwise holomorphicity is a consequence of the first Higgs
equation. No graph data enter the definition of this set. -/
def HiggsOfDegreeZero : Prop :=
  ∃ h : F.IsHiggs I K θ η,
    F.metricDegree K θ η H G metric (F.fiberwise_of_pseudoholomorphic I K h.1)
      ω₁ ω₂ 0 0 μ = 0

/-- The bijection in Theorem 1.13 for zero basic corrections. Only
Higgs maps need the degree calculation and only flat maps need the
transgressed primitive. Both directions preserve the original map. -/
def metricDegreeZeroEquiv (hn : 0 < sourceDim B V)
    (D : ∀ f : SmoothMorphism P Q, ∀ h : f.IsHiggs I K θ η,
      f.DegreeHypotheses K θ η H G metric (f.fiberwise_of_pseudoholomorphic I K h.1)
        ω₁ ω₂ 0 0 μ L)
    (T : ∀ f : SmoothMorphism P Q, ∀ h : f.FiberwiseHolomorphic, f.IsFlat H G →
      ∃ (β : Bochner.Primitive g) (t : BetaCharts V N (Module.finrank ℝ V / 2) ν
        (f.baseOperators K θ η H G metric h b) β), t.Harmonic) :
    {f : SmoothMorphism P Q // f.FiberwiseHolomorphic ∧ f.IsFlat H G} ≃
    {f : SmoothMorphism P Q // f.HiggsOfDegreeZero K θ η H G metric ω₁ ω₂ μ} where
  toFun f := ⟨f.val, by
    obtain ⟨β,t,ht⟩ := T f.val f.property.1 f.property.2
    have h := f.val.flat_to_higgs_in_base K θ η H G metric f.property.1 b t ht f.property.2
    exact ⟨h, (f.val.metric_degree_criterion K θ η H G metric f.property.1 ω₁ ω₂
      0 0 μ hn (D f.val h)).1 f.property.2⟩⟩
  invFun f := ⟨f.val, by
    obtain ⟨h,h0⟩ := f.property
    have hF := f.val.fiberwise_of_pseudoholomorphic I K h.1
    exact ⟨hF, ((f.val.metric_degree_criterion K θ η H G metric hF ω₁ ω₂
      0 0 μ hn (D f.val h)).2 h).2.mpr h0⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SmoothMorphism
end
end NonlinearBKNMorphism.Graphs
