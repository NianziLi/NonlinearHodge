import NonlinearBKNMorphism.Geometry.Correspondence.AmpleDensity

/-!
# Theorem 1.5 for compact Fano fibers

A positive tensor power of the anticanonical line realizes the
projective embedding. The construction works with this embedding
and the given Kähler-type representation, without choosing an
Einstein metric.
-/

noncomputable section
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

/-- Theorem 1.5 for compact Fano fibers. -/
theorem fano_sections (h : AmpleAnticanonical L) :
    let b := euclidean L
    ∃ (M : MatrixMetric L) (ha : (matrix L b M).HasAction),
      let Z := (matrix L b M).matched ha ⟨hk.realForm,hk.realForm_isKahler⟩
      M.group = (matrixMetric L).group ∧
      IsAdmissible (toModel L b) ∧ IsAdmissible (fromModel L b) ∧
      (∀ x : L.Total, (standard L).projection (totalEquiv L b x) = L.projection x) ∧
      ∀ A : HiggsGerms.Sheets K,
        Z.splitting.LinearizedSections hk.hermitian_form (hilbert L) (Z.realization A) := by
  exact positive_sections L hk (positive_of_ample L h)

end NonlinearBKNMorphism.Rechart
