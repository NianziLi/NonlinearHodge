import NonlinearBKNMorphism.Geometry.Correspondence.FanoZero
import NonlinearBKNMorphism.Geometry.Correspondence.FanoEuclidean

/-! # Fano section criterion without dimensional side conditions -/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Hamiltonian Coupling Sections Bochner MeasureTheory SmoothMorphism
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

attribute [local instance] comparisonReal comparisonTower comparisonManifold comparisonConnected
  comparisonMeasurable comparisonBorel comparisonSpace comparisonBorelSpace
  quotientMeasurable quotientBorel chartsModule chartsTower
set_option maxHeartbeats 3800000
open ProjectiveMonodromy

open ComplexFiberBundle.Geometry.HarmonicMetrics

open HarmonicMetric HarmonicMetric.VerticalDet

set_option synthInstance.maxHeartbeats 350000
set_option maxSynthPendingDepth 6

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K}
    [Nonempty L.Y.carrier]

local notation "B" => K.S.model
local notation "V" => L.Y.model
local notation "P₀" => monodromyBundle L


variable {Ω : Subfibrations.TwoForm K.S.model K.S.carrier}
    (hΩ : Subfibrations.Hermitian (baseComplex K.S.model K.S.carrier) Ω)
    (h : HilbertModel L.Y.model)

namespace Splitting

variable (s : Splitting.{0,0} L) (X : Realization s.reduction)

theorem fano_zero_sections (hX : X.Smooth)
    (hz : Module.finrank ℂ B = 0 ∨ Subsingleton V) : s.FanoSections hΩ h X := by
  let _ := h.aligned
  obtain ⟨C,hC⟩ := X.exists_dolbeault_cover hX
  have hr := fun x => (s.axes x).harmonic_iff.mpr (s.harmonic x)
  have hd := RealConnection.inducesDbar P₀ s.H
  have ha := RealConnection.inducesPartial P₀ s.H
  have hK : IsTotalConnection P₀ s.partialOperator s.dolbeault s.θ s.θbar (realConnection L) := by
    rw [← s.reduction.total]
    exact totalConnection_spec P₀ s.H s.partialOperator s.dolbeault s.θ s.θbar
      s.charts.conjugate ha hd
  have hc : FanoConclusion s.g s.partialOperator s.dolbeault s.θ s.θbar
      (realConnection L) C hC hΩ :=
    fano_zero C hC (realConnection L) hz hΩ ha hd
      (HolomorphicAxes.relativeLift s.axes ha) (HolomorphicAxes.lifting s.axes hd)
      s.preserves s.charts.conjugate hK (flat L) (axes_higgs hd s.axes hr _ hC)
  refine ⟨C,hC,hc,fun u => (hc u).1.trans ?_⟩
  exact ⟨fun ⟨hu,he⟩ => ⟨(X.higgsAlong_iff u).mpr hu,he⟩,
    fun ⟨hu,he⟩ => ⟨(X.higgsAlong_iff u).mp hu,he⟩⟩

end Splitting

namespace MatrixMetric

variable (m : MatrixMetric L)

theorem fano_all {κ : SuspendedMetric.Tensor K.S}
    (hk : SuspendedMetric.Kahler K.S κ) (A : HiggsGerms.Sheets K)
    (l : ℝ) (hl : 0 < l) (ke : m.Einstein h l) :
    let X := m.matched (m.hasAction_of_einstein h l hl.ne' ke)
      ⟨hk.realForm,hk.realForm_isKahler⟩
    X.splitting.FanoSections hk.hermitian_form h (X.realization A) := by
  let Z := m.matched (m.hasAction_of_einstein h l hl.ne' ke)
    ⟨hk.realForm,hk.realForm_isKahler⟩
  by_cases hn : Module.finrank ℂ B = 0
  · exact Z.splitting.fano_zero_sections hk.hermitian_form h (Z.realization A)
      (Z.smooth A) (.inl hn)
  rcases subsingleton_or_nontrivial V with hv|hv
  · exact Z.splitting.fano_zero_sections hk.hermitian_form h (Z.realization A)
      (Z.smooth A) (.inr hv)
  exact m.fano_einstein h hk A l hl ke (Nat.pos_of_ne_zero hn)

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover

namespace NonlinearBKNMorphism.Rechart

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open Graphs.Suspension.PathCover RicciVolume
open ComplexFiberBundle.Geometry.HarmonicMetrics
open Bochner Sections
open scoped Manifold ContDiff Topology

attribute [local instance] structureAction tensorAction
attribute [local instance] comparisonReal comparisonTower comparisonManifold comparisonConnected
  comparisonMeasurable comparisonBorel comparisonSpace comparisonBorelSpace
  quotientMeasurable quotientBorel nonemptyStandard
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 320000

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K} [Nonempty L.Y.carrier]
    (m : MatrixMetric L)

local notation "N" => matrix L (euclidean L) m

/-- The two bundles are identified by the original identity on each
fiber, including rank zero. The construction works for every choice
of local covering sheets on the base. -/
theorem fano_all
    {κ : SuspendedMetric.Tensor K.S} (hk : SuspendedMetric.Kahler K.S κ)
    (l : ℝ) (hl : 0 < l) (ke : m.EinsteinMetric l) :
    let b := euclidean L
    let Z := (N).matched ((N).hasAction_of_einstein (hilbert L) l hl.ne'
      (euclidean_einstein m l ke)) ⟨hk.realForm,hk.realForm_isKahler⟩
    IsAdmissible (toModel L b) ∧ IsAdmissible (fromModel L b) ∧
    (∀ x : L.Total, (standard L).projection (totalEquiv L b x) = L.projection x) ∧
    ∀ A : HiggsGerms.Sheets K,
      Z.splitting.FanoSections hk.hermitian_form (hilbert L) (Z.realization A) :=
  ⟨(admissible L _).1,(admissible L _).2,totalEquiv_projection L _,fun A =>
    (N).fano_all (hilbert L) hk A l hl (euclidean_einstein m l ke)⟩

end NonlinearBKNMorphism.Rechart
