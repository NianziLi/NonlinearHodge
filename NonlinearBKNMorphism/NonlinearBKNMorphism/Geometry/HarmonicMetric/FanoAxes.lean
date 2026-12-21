import NonlinearBKNMorphism.Geometry.HarmonicMetric.AxisAnti
import NonlinearBKNMorphism.Geometry.HarmonicMetric.FanoCharts
import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalCover
import NonlinearBKNMorphism.Geometry.Correspondence.AxesCoordinates

/-!
# Fano criterion with the Higgs equations derived from the harmonic axes

The degree may be evaluated in any smooth projection atlas, using
any smooth fiber metric. A positive Einstein equation is needed only
in one atlas for the harmonic fiber metric.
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

local instance fanoAxesRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance fanoAxesRealDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance fanoAxesComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {g : FiberwiseKahlerMetric P} {H : RealConnection B E P.f}
    {A : AlmostConnection P} {D : QuotientDbar P} {θ : AlmostHiggsField P}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    (realizes : RealizesDbar P D)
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

variable {m : FiberComoment B E P.f}
  (r : (x : X) → HolomorphicAxes H θ θbar m x (U x) (ι x))
  (hp : m.Parallel H) (he : Equivariant g m) (hr : RelativeLaw g m)
  (hs : PreservesFiberForm g H) (ht : ∀ x, (r x).pair.Harmonic)

local notation "K" => totalConnection P H θ θbar
  (HarmonicCharts.conjugate (HarmonicCharts.of_coordinates r hp he hr hs ht))


local notation "dimB" => Module.finrank ℂ B

omit [IsManifold 𝓘(ℂ,B × E) 1 X] [MeasurableSpace B] [BorelSpace B]
    [MeasurableSpace S] [BorelSpace S] [CompactSpace S] [FiniteDimensional ℂ E]
    [Nontrivial F] [FiniteDimensional ℂ F] in
include r ht hd in
theorem axes_higgs (C : Graphs.ComplexCoordinates.Cover
    (Graphs.dolbeaultJ P D).endomorphism (B × E)) (hC : C.Smooth) :
    (Graphs.realHiggs P θ).Integrable C := by
  have h := HolomorphicAxes.integrable (E := B × E) r ht
  rw [Graphs.inducedJ_eq_dolbeault H D hd] at h
  exact h C hC

variable (l : ℝ) (hl : 0 < l)
    (ke : ∃ (C : Graphs.BaseCover (Graphs.dolbeaultJ P D)) (hC : C.toCover.Smooth),
        Einstein C hC g l)
    (R : Graphs.BaseCover (Graphs.dolbeaultJ P D)) (hR : R.toCover.Smooth)
    (k : FiberwiseKahlerMetric P)

include hl ke ha hd dΩ in
theorem fano_from_axes (hn : 0 < dimB)
    (flat : Graphs.FlatConnection (P := P) K) :
    ∀ u : SmoothSection B E P.f,
      (IsFlat u K ↔ IsHiggsSection P u D θ ∧ tangentDegree R hR realizes k Ω hΩ u = 0) ∧
      (IsFlat u K → ∃ (F : CenteredCover P u X) (h : F.Conditions O),
        let hA := HolomorphicAxes.relativeLift r ha
        let hD := HolomorphicAxes.lifting r hd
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
  obtain ⟨C,hC,hke⟩ := ke
  have higgs := axes_higgs hd r ht _ (Graphs.preferredCover_smooth (Graphs.dolbeaultJ P D) realizes)
  have hU := HolomorphicAxes.preservesAnti r
  have hA := HolomorphicAxes.relativeLift r ha
  have hD := HolomorphicAxes.lifting r hd
  have all := fano_from_coordinates C hC realizes l hl hke ha hd hΩ dΩ
    r hp he hr hs ht hn hA hD flat higgs hU
  intro u
  rw [← degree_independent C hC realizes R hR g Ω hΩ u hn (closedPowerOn_of_closed hΩ.1 dΩ _) k]
  exact all u

end NonlinearBKNMorphism.HarmonicMetric
