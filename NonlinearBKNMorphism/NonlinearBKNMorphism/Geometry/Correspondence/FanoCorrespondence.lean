import NonlinearBKNMorphism.Geometry.Correspondence.SectionSimpson
import NonlinearBKNMorphism.Geometry.Correspondence.FanoSections

/-!
# Section correspondence for a compact Fano fiber

Both pullbacks are read using the same harmonic metric. The identification
is over the original base and applies simultaneously to all sections and
to every choice of local sheets.
-/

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

/-- The degree criterion, both separate linearizations, and the
Simpson relation for their actual operators on simultaneous sections. -/
def SimpsonSections : Prop :=
  let _ := h.aligned
  ∃ (C : BaseCover (dolbeaultJ P₀ s.dolbeault)) (hC : C.toCover.Smooth),
    FanoConclusion s.g s.partialOperator s.dolbeault s.θ s.θbar
      (realConnection L) C hC hΩ ∧
    ∀ u : SmoothSection B V (P₀).f,
      (IsFlat u (realConnection L) ↔ ∃ hu : X.HiggsAlong u,
        twoDegree Ω hΩ (s.sectionLine h X C hC u hu).c₁ = 0) ∧
      (IsFlat u (realConnection L) → FlatLinearization (P := P₀) u (realConnection L)) ∧
      (∀ hu : X.HiggsAlong u, s.HiggsLinearization h X C hC u hu) ∧
      ∀ hu : X.HiggsAlong u, IsFlat u (realConnection L) →
        SectionSimpson s.g s.partialOperator s.dolbeault s.θ s.θbar
          (realConnection L) C hC (s.section_integrable C hC) u ((X.higgsAlong_iff u).mp hu)

theorem simpson_sections (hf : s.FanoSections hΩ h X) : s.SimpsonSections hΩ h X := by
  let _ := h.aligned
  obtain ⟨C,hC,hg,hw⟩ := s.linearized_sections hΩ h X hf
  exact ⟨C,hC,hg,fun u => ⟨(hw u).1,(hw u).2.1,(hw u).2.2,
    fun hu hf' => hg.section_simpson (s.section_integrable C hC) ((X.higgsAlong_iff u).mp hu) hf'⟩⟩

theorem simpsonSections_iff : s.SimpsonSections hΩ h X ↔ s.FanoSections hΩ h X := by
  refine ⟨?_, s.simpson_sections hΩ h X⟩
  rintro ⟨C,hC,hg,hw⟩
  exact ⟨C,hC,hg,fun u => (hw u).1⟩

end Splitting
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

attribute [local instance] realModel realTower realManifold

variable {K : KahlerBase.{0}} (L : ReductiveOfKahlerType K)

variable [Nonempty L.Y.carrier] [CompactSpace L.Y.carrier]
    {κ : SuspendedMetric.Tensor K.S} (hk : SuspendedMetric.Kahler K.S κ)

/-- Theorem 1.5, including both directions of the metric identification. -/
theorem fano_simpson_sections (h : AmpleAnticanonical L) :
    let b := euclidean L
    ∃ (M : MatrixMetric L) (ha : (matrix L b M).HasAction),
      let Z := (matrix L b M).matched ha ⟨hk.realForm,hk.realForm_isKahler⟩
      M.group = (matrixMetric L).group ∧
      IsAdmissible (toModel L b) ∧ IsAdmissible (fromModel L b) ∧
      (∀ x : L.Total, (standard L).projection (totalEquiv L b x) = L.projection x) ∧
      ∀ A : HiggsGerms.Sheets K,
        Z.splitting.SimpsonSections hk.hermitian_form (hilbert L) (Z.realization A) := by
  obtain ⟨M,ha,hm,ht,hf,he,hs⟩ := fano_sections L hk h
  refine ⟨M,ha,hm,ht,hf,he,fun A => ?_⟩
  let Z := (matrix L (euclidean L) M).matched ha ⟨hk.realForm,hk.realForm_isKahler⟩
  exact Z.splitting.simpson_sections hk.hermitian_form (hilbert L) (Z.realization A)
    ((Z.splitting.linearizedSections_iff hk.hermitian_form (hilbert L) (Z.realization A)).mp (hs A))

end NonlinearBKNMorphism.Rechart
