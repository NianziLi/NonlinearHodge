import NonlinearBKNMorphism.Geometry.Correspondence.GraphEnergies
import NonlinearBKNMorphism.Geometry.Correspondence.FormContinuity
import NonlinearBKNMorphism.Geometry.Correspondence.BundleHamiltonian
import NonlinearBKNMorphism.Analysis.Bochner.GlobalEnergy

/-!
# The degree identity for arbitrary fiberwise holomorphic morphisms

The two ambient forms and the energy difference determine the trace
of the basic correction. Its integrability therefore follows from the
pointwise identity. Neither a morphism equation nor a balanced metric
is required for this part of Theorem 6.10.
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

variable {I : TotalJ P} {K : TotalJ Q} {θ : HiggsTensor P} {η : HiggsTensor Q}
    {H : Horizontal P} {G : Horizontal Q} {metric : GraphMetric P Q I}
    {ω₁ : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    {ω₂ : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ}
    {ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ}

namespace SmoothMorphism

variable
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    {M : Z → Type*} [∀ z, LieRing (M z)] [∀ z, LieAlgebra ℂ (M z)] [∀ z, Module ℝ (M z)]
    (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)
    (d : FactorData I θ H metric.first (firstModel metric) ω₁ ζ₁ L)
    (e : FactorData K η G metric.second (secondModel metric) ω₂ ζ₂ M)
    (cm : ContinuousForm (B × V) (fun y => (metric.source y).realPart))
    (r : ContinuousData I θ H ω₁) (s : ContinuousData K η G ω₂)

include d e cm r s in
/-- Reconstruct the trace of the correction without any continuity hypothesis
on the base forms. The harmonic curvature identity holds for the graph of
every smooth fiberwise holomorphic map. -/
theorem basicTrace_of_factors :
    Continuous ((F.unitaryChart metric hf).basicTrace ζ₁ ζ₂) := by
  let C := F.unitaryChart metric hf
  have u := F.unitaryChart_isUnitaryFor metric hf
  have ha := C.continuous_firstTrace u cm r d.alt
  have hb := C.continuous_secondTrace u cm r s e.alt
  have ht := C.continuous_tangentialTrace u cm r s d.res e.res
  have E := C.regularEnergies_of_continuous u cm r s d.res e.res
  refine (((ha.add hb).add ht).sub (E.prime.sub E.doublePrime)).congr fun x => ?_
  let p := ProductRestrictions.forms K θ η H G metric F hf ω₁ ω₂ (F.restrictions_of_factors hf d e)
  have a : Frame.prime (C.operators K θ η H G) x - Frame.doublePrime (C.operators K θ η H G) x =
      Frame.density (C.coeff K θ η H G) C.tangent (C.productPair K θ η H G ω₁ ω₂ p)
        (C.basicSum ζ₁ ζ₂) x :=
    Frame.harmonic_difference _ _ _ _ _ (F.graph_compatible hf d e) (F.graph_minimal hf d e p)
      (F.graph_curvature hf d e) x
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [a, GraphChart.product_density]
  change _ = C.basicTrace ζ₁ ζ₂ x
  abel

variable [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

include d e cm r s in
/-- Apply Theorem 6.10(i) with separate data on the two bundles. -/
theorem degree_identity_of_factors (hn : 0 < sourceDim B V) :
    ((∫ x, Frame.prime ((F.unitaryChart metric hf).operators K θ η H G) x ∂μ) -
      (∫ x, Frame.doublePrime ((F.unitaryChart metric hf).operators K θ η H G) x ∂μ) =
      sourceDim B V * F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ) ∧
    (F.IsFlat H G → F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ = 0) ∧
    (F.IsHiggs I K θ η → 0 ≤ F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ ∧
      (F.IsFlat H G ↔ F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ = 0)) := by
  let C := F.unitaryChart metric hf
  have u := F.unitaryChart_isUnitaryFor metric hf
  have E := C.regularEnergies_of_continuous u cm r s d.res e.res
  have hi : ∀ {f : X → ℝ}, Continuous f → Integrable f μ :=
    fun {_} a => a.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let p := ProductRestrictions.forms K θ η H G metric F hf ω₁ ω₂ (F.restrictions_of_factors hf d e)
  exact C.morphism_degree_pullback K θ η H G ω₁ ω₂ p ζ₁ ζ₂ μ
    (ha := hi (C.continuous_firstTrace u cm r d.alt))
    (hd := hi (C.continuous_secondTrace u cm r s e.alt))
    (hz := hi (F.basicTrace_of_factors hf d e cm r s))
    (ht := hi (C.continuous_tangentialTrace u cm r s d.res e.res))
    (d := F.graphDirection hf d e) hf hn (F.graph_compatible hf d e)
    (F.graph_minimal hf d e p) (F.graph_curvature hf d e) E.prime E.doublePrime

end SmoothMorphism

namespace Hamiltonian

open Sections Bochner SmoothMorphism
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

variable {R T : Type u}
    [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedSpace ℂ R]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedSpace ℂ T]
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {M : Z → Type*} [∀ z, LieRing (M z)] [∀ z, LieAlgebra ℂ (M z)]
    [∀ z, Module ℝ (M z)] [∀ z, IsScalarTower ℝ ℂ (M z)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    {E' ι' : Z → Type*} [∀ z, AddCommGroup (E' z)] [∀ z, Module ℂ (E' z)]
    {H : RealConnection B V P.f} {G : RealConnection B W Q.f}
    {g₁ : FiberwiseKahlerMetric P} {g₂ : FiberwiseKahlerMetric Q}
    {θ : AlmostHiggsField P} {η : AlmostHiggsField Q}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {ηbar : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z}
    (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))
    (c : (x : X) → Presentation g₁ H θ θbar x R (L x) (E x) (ι x))
    (d : (z : Z) → Presentation g₂ G η ηbar z T (M z) (E' z) (ι' z))
    (hs : SmoothConjugateField P θbar) (ht : SmoothConjugateField Q ηbar)
    {Ω₁ : Subfibrations.TwoForm (B × V) X} {Ω₂ : Subfibrations.TwoForm (B × W) Z}
    [FiniteDimensional ℝ B]
    {ζ₁ ζ₂ : Subfibrations.TwoForm B S}
    (corr₁ : Corrected c Ω₁ ζ₁) (corr₂ : Corrected d Ω₂ ζ₂)
    (ind₁ : Induces g₁ H (fun x => bilinear (Global.val Ω₁ x)))
    (ind₂ : Induces g₂ G (fun z => bilinear (Global.val Ω₂ z)))
    (flat₁ : ∀ x, (c x).Flat) (higgs₁ : ∀ x, (c x).Higgs)
    (flat₂ : ∀ z, (d z).Flat) (higgs₂ : ∀ z, (d z).Higgs)
    [MeasurableSpace X] [MeasurableSpace (B × V)]
    {μ : Measure X} {ν : Measure (B × V)}
    (smooth₁ : Subfibrations.SmoothTwo Ω₁) (smooth₂ : Subfibrations.SmoothTwo Ω₂)
    (closed₁ : Subfibrations.ClosedTwo Ω₁) (closed₂ : Subfibrations.ClosedTwo Ω₂)

local notation "mGraph" => bundleMetric H g₁ g₂ h
local notation "leftData" =>
  factors c hs Ω₁ ζ₁ corr₁ (firstModel mGraph) ind₁ flat₁ higgs₁
local notation "rightData" =>
  factors d ht Ω₂ ζ₂ corr₂ (secondModel mGraph) ind₂ flat₂ higgs₂

open Coupling.Global

variable [OpensMeasurableSpace X] [CompactSpace X]
    [BorelSpace (B × V)] [Measure.IsAddHaarMeasure ν]
    (degreeAtlas : VolumeAtlas μ ν)
    (jac : ∀ i, ContinuousOn (degreeAtlas.patch i).jac (degreeAtlas.patch i).chart.source)
    (cont : ContinuousForm (B × V) (fun x => (h x).fundamentalForm))

local notation "I₁" => inducedJ P H
local notation "I₂" => inducedJ Q G
local notation "T₁" => realHiggs P θ
local notation "T₂" => realHiggs Q η
local notation "D₁" => shiftedHorizontal P H θ θbar hs
local notation "D₂" => shiftedHorizontal Q G η ηbar ht
local notation "ω₁" => (fun x => bilinear (Global.val Ω₁ x))
local notation "ω₂" => (fun z => bilinear (Global.val Ω₂ z))
local notation "basic" => (fun (ζ : Subfibrations.TwoForm B S) s => bilinear (Global.val ζ s))

include smooth₁ smooth₂ cont jac corr₁ corr₂ ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ in
/-- Theorem 6.10(i) on the original bundle data. The two corrections
are characterized by the horizontal restriction equations. -/
theorem degree_identity_of_corrected (hn : 0 < sourceDim B V) :
    ((∫ x, Frame.prime ((F.unitaryChart mGraph hf).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) -
      (∫ x, Frame.doublePrime ((F.unitaryChart mGraph hf).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) =
      sourceDim B V * F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf ω₁ ω₂
        (basic ζ₁) (basic ζ₂) μ) ∧
    (F.IsFlat D₁ D₂ → F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf ω₁ ω₂
      (basic ζ₁) (basic ζ₂) μ = 0) ∧
    (F.IsHiggs I₁ I₂ T₁ T₂ → 0 ≤ F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf ω₁ ω₂
      (basic ζ₁) (basic ζ₂) μ ∧ (F.IsFlat D₁ D₂ ↔ F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf
        ω₁ ω₂ (basic ζ₁) (basic ζ₂) μ = 0)) := by
  let _ : IsLocallyFiniteMeasure μ := degreeAtlas.locallyFinite jac
  let _ : μ.IsOpenPosMeasure := degreeAtlas.openPos
  exact F.degree_identity_of_factors (metric := mGraph) hf leftData rightData
    (continuous_sourceMetric H h cont)
    (bundle_continuousData P H θ θbar hs (continuousForm_of_smooth smooth₁))
    (bundle_continuousData Q G η ηbar ht (continuousForm_of_smooth smooth₂)) μ hn

include smooth₁ smooth₂ closed₁ closed₂ cont jac ind₁ ind₂ flat₁ higgs₁ flat₂ higgs₂ in
/-- A unique pair of smooth corrections, constructed before choosing the
morphism, gives the energy identity and the two degree criteria for all
fiberwise holomorphic smooth maps between the given bundles. -/
theorem morphism_degree_of_closed [ConnectedSpace Y] [ConnectedSpace U]
    (moment₁ : SmoothAlong (V := V) P.f (realPotential c))
    (moment₂ : SmoothAlong (V := W) Q.f (realPotential d))
    (C₁ : CurvatureHamiltonian H Ω₁ (realPotential c))
    (C₂ : CurvatureHamiltonian G Ω₂ (realPotential d))
    (hn : 0 < sourceDim B V) :
    ∃! z : Subfibrations.TwoForm B S × Subfibrations.TwoForm B S,
      (Subfibrations.SmoothTwo z.1 ∧ Corrected c Ω₁ z.1) ∧
      (Subfibrations.SmoothTwo z.2 ∧ Corrected d Ω₂ z.2) ∧
      ∀ F : SmoothMorphism P Q, ∀ hf : F.FiberwiseHolomorphic,
      ((∫ x, Frame.prime ((F.unitaryChart mGraph hf).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) -
        (∫ x, Frame.doublePrime ((F.unitaryChart mGraph hf).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) =
        sourceDim B V * F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf ω₁ ω₂
          (basic z.1) (basic z.2) μ) ∧
      (F.IsFlat D₁ D₂ → F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf ω₁ ω₂
        (basic z.1) (basic z.2) μ = 0) ∧
      (F.IsHiggs I₁ I₂ T₁ T₂ → 0 ≤ F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf ω₁ ω₂
        (basic z.1) (basic z.2) μ ∧ (F.IsFlat D₁ D₂ ↔ F.metricDegree I₂ T₁ T₂ D₁ D₂ mGraph hf
          ω₁ ω₂ (basic z.1) (basic z.2) μ = 0)) := by
  let _ := realBaseSmooth B S
  obtain ⟨z₁,⟨h₁,c₁⟩,u₁⟩ :=
    correction c Ω₁ ind₁ (bundle_submersion P) smooth₁ closed₁
      (smooth_block H smooth₁) (moment₁.total_smooth P.smooth) (bundle_hamiltonian_cover moment₁ C₁)
  obtain ⟨z₂,⟨h₂,c₂⟩,u₂⟩ :=
    correction d Ω₂ ind₂ (bundle_submersion Q) smooth₂ closed₂
      (smooth_block G smooth₂) (moment₂.total_smooth Q.smooth) (bundle_hamiltonian_cover moment₂ C₂)
  refine ⟨(z₁,z₂),⟨⟨h₁,c₁⟩,⟨h₂,c₂⟩,?_⟩,fun z hz =>
    Prod.ext (u₁ _ hz.1) (u₂ _ hz.2.1)⟩
  intro F hf
  exact degree_identity_of_corrected F hf h c d hs ht c₁ c₂ ind₁ ind₂ flat₁ higgs₁ flat₂
    higgs₂ smooth₁ smooth₂ degreeAtlas jac cont hn

end Hamiltonian

end
end NonlinearBKNMorphism.Graphs
