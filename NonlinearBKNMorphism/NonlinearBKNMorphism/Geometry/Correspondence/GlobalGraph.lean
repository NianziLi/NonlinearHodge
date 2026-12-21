import NonlinearBKNMorphism.Geometry.Correspondence.GraphStokes
import NonlinearBKNMorphism.Geometry.Correspondence.LocalTraces
import NonlinearBKNMorphism.Analysis.Bochner.GlobalEnergy

/-!
# The graph correspondence by integration on the source

The metric used to define the degree need not agree with the auxiliary
volume used for horizontal integration. In particular the latter may
depend on the map. Only the two original forms and the metric are used
to evaluate the four degree integrals.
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

variable {I : TotalJ P} {K : TotalJ Q} {θ : HiggsTensor P} {η : HiggsTensor Q}
    {H : Horizontal P} {G : Horizontal Q} {metric : GraphMetric P Q I}
    {ω₁ : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    {ω₂ : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ}
    {ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    {M : Z → Type*} [∀ z, LieRing (M z)] [∀ z, LieAlgebra ℂ (M z)] [∀ z, Module ℝ (M z)]
    (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)
    (d : FactorData I θ H metric.first (firstModel metric) ω₁ ζ₁ L)
    (e : FactorData K η G metric.second (secondModel metric) ω₂ ζ₂ M)


open Bochner

variable [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    [MeasurableSpace (B × V)] [BorelSpace (B × V)] [FiniteDimensional ℝ B]
    {μ : Measure X} {ν : Measure (B × V)} [Measure.IsAddHaarMeasure ν]
    (atlas : VolumeAtlas μ ν)
    (hj : ∀ i, ContinuousOn (atlas.patch i).jac (atlas.patch i).chart.source)
    {a : ℕ} (b : S → Module.Basis (Fin a) ℂ B)

/-- Local data used on the flat locus. The auxiliary atlas is on X.
The form is constructed from the two Hamiltonians by GraphPotentials.form. -/
def HorizontalData (ν : Measure (B × V)) : Prop :=
  ∃ (σ : Measure X) (A : VolumeAtlas σ ν) (m : ℕ)
    (g : HorizontalBalance A B m
      (fun (x : X) (j : Fin a) => (F.unitaryChart metric hf).normalLift K θ η H G x (b (P.f x) j))
      (fun (x : X) (j : Fin a) => (F.unitaryChart metric hf).normalLift K θ η H G x (Complex.I • b (P.f x) j))),
    Nonempty (F.GraphPotentials hf d e b g)

variable (cm : ContinuousForm (B × V) (fun y => (metric.source y).realPart))
    (r : ContinuousData I θ H ω₁) (s : ContinuousData K η G ω₂)

include hj in
/-- The two implications for an arbitrary degree metric. The auxiliary
Stokes argument needs no positivity, compactness or comparison assumption
on a separately chosen fiber measure. -/
theorem horizontal_correspondence (hn : 0 < sourceDim B V)
    (R : F.RegularTraces hf K θ η H G metric ω₁ ω₂ ζ₁ ζ₂)
    (T : F.IsFlat H G → F.HorizontalData hf d e b ν) :
    (F.IsFlat H G → F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ = 0 ∧
      F.IsHiggs I K θ η) ∧
    (F.IsHiggs I K θ η → 0 ≤ F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ ∧
      (F.IsFlat H G ↔ F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ = 0)) := by
  let _ : IsLocallyFiniteMeasure μ := atlas.locallyFinite hj
  let _ : μ.IsOpenPosMeasure := atlas.openPos
  have deg (h : F.IsHiggs I K θ η) := F.metric_degree_criterion K θ η H G metric hf
    ω₁ ω₂ ζ₁ ζ₂ μ hn (F.degree_of_factors hf d e μ h R)
  refine ⟨fun h => ?_, fun h => (deg h).2 h⟩
  obtain ⟨_,_,_,_,⟨p⟩⟩ := T h
  have hg := p.flat_to_higgs h
  exact ⟨(deg hg).1 h, hg⟩

include hj cm r s in
/-- Theorem 1.12 in adapted volume charts. No analytic conditions are
imposed on the four graph traces or on transgressed one-forms. -/
theorem graph_correspondence [IsManifold 𝓘(ℝ,B) 1 S]
    (hz : ∀ z, (ζ₁ z + ζ₂ z).IsAlt)
    (cz : ContinuousForm B (M := S) (fun z => ζ₁ z + ζ₂ z))
    (hn : 0 < sourceDim B V)
    (T : F.IsFlat H G → F.HorizontalData hf d e b ν) :
    (F.IsFlat H G → F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ = 0 ∧
      F.IsHiggs I K θ η) ∧
    (F.IsHiggs I K θ η → 0 ≤ F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ ∧
      (F.IsFlat H G ↔ F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ = 0)) :=
  F.horizontal_correspondence hf d e atlas hj b hn
    (F.regularTraces_of_continuous hf d e cm r s hz cz) T

/-- The map-preserving equivalence of Theorem 1.13 at zero correction.
The horizontal atlas need only be constructed for flat morphisms. -/
def graphDegreeZeroEquiv
    (jac : ∀ i, ContinuousOn (atlas.patch i).jac (atlas.patch i).chart.source)
    (cm : ContinuousForm (B × V) (fun y => (metric.source y).realPart))
    (r : ContinuousData I θ H ω₁) (s : ContinuousData K η G ω₂)
    (p : FactorData I θ H metric.first (firstModel metric) ω₁ 0 L)
    (q : FactorData K η G metric.second (secondModel metric) ω₂ 0 M)
    (hn : 0 < sourceDim B V)
    (T : ∀ f : SmoothMorphism P Q, ∀ h : f.FiberwiseHolomorphic, f.IsFlat H G →
      f.HorizontalData h p q b ν) :
    {f : SmoothMorphism P Q // f.FiberwiseHolomorphic ∧ f.IsFlat H G} ≃
    {f : SmoothMorphism P Q // f.HiggsOfDegreeZero K θ η H G metric ω₁ ω₂ μ} where
  toFun f := ⟨f.val, by
    have hF := f.property.1
    obtain ⟨z,h⟩ := (f.val.horizontal_correspondence hF p q atlas jac b hn
      (f.val.regularTraces_zero hF cm r s p q) (T f.val hF)).1 f.property.2
    exact ⟨h,z⟩⟩
  invFun f := ⟨f.val, by
    obtain ⟨h,z⟩ := f.property
    have hF := f.val.fiberwise_of_pseudoholomorphic I K h.1
    exact ⟨hF, ((f.val.horizontal_correspondence hF p q atlas jac b hn
      (f.val.regularTraces_zero hF cm r s p q) (T f.val hF)).2 h).2.mpr z⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SmoothMorphism
end
end NonlinearBKNMorphism.Graphs
