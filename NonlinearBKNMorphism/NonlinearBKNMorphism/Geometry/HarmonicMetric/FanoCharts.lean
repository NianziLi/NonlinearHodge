import NonlinearBKNMorphism.Geometry.HarmonicMetric.FanoMetric
import NonlinearBKNMorphism.Geometry.HarmonicMetric.FanoNormalization
import NonlinearBKNMorphism.Geometry.HarmonicMetric.GeneratorBracket
import NonlinearBKNMorphism.Geometry.Graphs.HiggsChange

/-!
# Fano criterion for harmonic charts

The projected harmonic equations express the real curvature as a
bracket of the real Higgs generators. The bracket identity holds as a
germ of vector fields, so that its derivative computes the infinitesimal
action on the determinant. This gives the normalization on the
curvature with no independent scalar condition on the comoment.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℂ,B × E) 1 X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

local notation "IB" => 𝓘(ℝ,B)

open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Bochner Graphs.Hamiltonian
open NonlinearBKNMorphism.Vanishing Coupling Coupling.Global MeasureTheory

open VerticalDet

local instance fanoChartsRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance fanoChartsRealDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance fanoChartsComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {g : FiberwiseKahlerMetric P} {H : RealConnection B E P.f}
    {A : AlmostConnection P} {D : QuotientDbar P} {θ : AlmostHiggsField P}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    (C : Graphs.BaseCover (Graphs.dolbeaultJ P D)) (hC : C.toCover.Smooth)
    (realizes : RealizesDbar P D)
    (l : ℝ) (hl : 0 < l) (ke : Einstein C hC g l)
    (ha : InducesPartial P H A) (hd : InducesDbar P H D)

local notation "O" => Centered.kahlerOperators g A D θ θbar

variable [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
    {Ω : Subfibrations.TwoForm B S}
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (dΩ : Subfibrations.ClosedTwo Ω)
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [Nontrivial F] [FiniteDimensional ℂ F] {U : X → Opens (B × F)} {ι : X → Type*}

open LocalField GeometricData

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] chartsModule chartsTower

variable (q : HarmonicCharts g H θ θbar U ι)
  (hc : ∀ x, ∀ a ∈ (q.presentation x).k, ∀ b ∈ (q.presentation x).k,
      ⁅a,b⁆ ∈ (q.presentation x).k)

local notation "dimB" => Module.finrank ℂ B

omit [IsManifold 𝓘(ℂ,B × E) 1 X] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace S] [BorelSpace S] [CompactSpace S] in
include hl ke ha hd hc in
theorem chart_normalization (hA : RelativeLift A)
    (hθ : (Graphs.realHiggs P θ).Integrable C.toCover)
    (hU : PreservesAnti P (fun x v => (P.T01 x).mkQ (θbar x (baseBar v)).val))
    (x : X) (v w : B) :
    realPotential q.presentation x ![v,w] =
      l⁻¹ * ((4 * Real.pi)⁻¹ * curvatureAction C hC g A x v w) := by
  have par := q.action.toFiberAction.localParallel q.conjugate q.law q.parallel q.induces
  have eq := (q.charts x).curvature_generators (q.fullEquations x) (hc x) v w
  exact normalized_potential C hC x q.presentation par q.induces q.smooth q.closed A
    q.conjugate hθ hU hl ke (q.fullEquations x) (hc x) v w
    (curvature_bracket C hC x A H ha hd hA θ θbar q.conjugate hθ hU v w eq)

local notation "Kq" => totalConnection P H θ θbar q.conjugate

include hl ke ha hd dΩ hc in
theorem fano_from_charts (hn : 0 < dimB)
    (hA : RelativeLift A) (hD : Lifting D) (flat : Graphs.FlatConnection (P := P) Kq)
    (higgs : (Graphs.realHiggs P θ).Integrable
      (Graphs.preferredCover (Graphs.dolbeaultJ P D) realizes))
    (hU : PreservesAnti P (fun x v => (P.T01 x).mkQ (θbar x (baseBar v)).val)) :
    ∀ u : SmoothSection B E P.f,
      (IsFlat u Kq ↔ IsHiggsSection P u D θ ∧ tangentDegree C hC realizes g Ω hΩ u = 0) ∧
      (IsFlat u Kq → ∃ (F : CenteredCover P u X) (h : F.Conditions O),
        let M := F.atlas h hA hD
        let R := F.realization h hA hD
        ContMDiffVectorBundle ∞ E M.realBundle.Fiber IB ∧ M.LinearHarmonic ∧
        (∀ s (v w : P.T10 (u.map s)),
          (inner ℂ (show E from R.pullbackEquiv s v) (show E from R.pullbackEquiv s w)).re =
            g.omegaRel.form _ (realRepresentative _ v) (P.J _ (realRepresentative _ w))) ∧
        ∀ i s, s ∈ (F.chart i).base.source →
          let t := (F.chart i).base s
          let Q := M.data i
          LinearHiggsAt (-lin ((F.chart i).horizontal O false)) (-Q.higgs) t ∧
          (∀ v w a, matrixCurvature (-lin Q.flatLift) v w t a = 0) ∧
          ∀ (v : B) (Z : B → E) (G : B × E → E →L[ℝ] E →L[ℝ] E),
            RealChart.pullback ((F.chart i).realCoefficient Kq)
              ((F.chart i).product.localGraph u) G (fun _ => v) Z t =
            fderiv ℝ Z t v + (Q.chern v t - Q.higgs v t -
              ContinuousLinearMap.adjoint (Q.higgs v t)) (Z t)) := by
  have par := q.action.toFiberAction.localParallel q.conjugate q.law q.parallel q.induces
  have moment := chart_normalization C hC l hl ke ha hd q hc hA
    (higgs.changeCover C.toCover) hU
  exact fano_from_metric C hC realizes l hl ke q.preserves q.conjugate ha hd hΩ dΩ
    q.presentation par q.flat q.higgs moment hn hA hD flat higgs hU

variable {m : FiberComoment B E P.f}
  (r : (x : X) → HolomorphicAxes H θ θbar m x (U x) (ι x))
  (hp : m.Parallel H) (he : Equivariant g m) (hr : RelativeLaw g m)
  (hs : PreservesFiberForm g H) (ht : ∀ x, (r x).pair.Harmonic)

local notation "K" => totalConnection P H θ θbar
  (HarmonicCharts.conjugate (HarmonicCharts.of_coordinates r hp he hr hs ht))

include hl ke ha hd dΩ in
/-- The curvature normalization and closure under brackets both follow
from the adapted coordinates and the geometric comoment laws. -/
theorem fano_from_coordinates (hn : 0 < dimB)
    (hA : RelativeLift A) (hD : Lifting D) (flat : Graphs.FlatConnection (P := P) K)
    (higgs : (Graphs.realHiggs P θ).Integrable
      (Graphs.preferredCover (Graphs.dolbeaultJ P D) realizes))
    (hU : PreservesAnti P (fun x v => (P.T01 x).mkQ (θbar x (baseBar v)).val)) :
    ∀ u : SmoothSection B E P.f,
      (IsFlat u K ↔ IsHiggsSection P u D θ ∧ tangentDegree C hC realizes g Ω hΩ u = 0) ∧
      (IsFlat u K → ∃ (F : CenteredCover P u X) (h : F.Conditions O),
        let M := F.atlas h hA hD
        let R := F.realization h hA hD
        ContMDiffVectorBundle ∞ E M.realBundle.Fiber IB ∧ M.LinearHarmonic ∧
        (∀ s (v w : P.T10 (u.map s)),
          (inner ℂ (show E from R.pullbackEquiv s v) (show E from R.pullbackEquiv s w)).re =
            g.omegaRel.form _ (realRepresentative _ v) (P.J _ (realRepresentative _ w))) ∧
        ∀ i s, s ∈ (F.chart i).base.source →
          let t := (F.chart i).base s
          let Q := M.data i
          LinearHiggsAt (-lin ((F.chart i).horizontal O false)) (-Q.higgs) t ∧
          (∀ v w a, matrixCurvature (-lin Q.flatLift) v w t a = 0) ∧
          ∀ (v : B) (Z : B → E) (G : B × E → E →L[ℝ] E →L[ℝ] E),
            RealChart.pullback ((F.chart i).realCoefficient K)
              ((F.chart i).product.localGraph u) G (fun _ => v) Z t =
            fderiv ℝ Z t v + (Q.chern v t - Q.higgs v t -
              ContinuousLinearMap.adjoint (Q.higgs v t)) (Z t)) := by
  exact fano_from_charts C hC realizes l hl ke ha hd hΩ dΩ
    (HarmonicCharts.of_coordinates r hp he hr hs ht)
    (HarmonicCharts.closed_of_coordinates r hp he hr hs ht) hn hA hD flat higgs hU

end NonlinearBKNMorphism.HarmonicMetric
