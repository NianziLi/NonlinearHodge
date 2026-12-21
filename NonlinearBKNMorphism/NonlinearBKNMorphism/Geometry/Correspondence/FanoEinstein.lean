import NonlinearBKNMorphism.Geometry.Correspondence.EinsteinAction
import NonlinearBKNMorphism.Geometry.Correspondence.FanoRealization

/-!
# The Fano section criterion using the Einstein metric alone

The Hamiltonian action on the model is constructed from the Einstein
equation by differentiating the change in volume.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open ProjectiveMonodromy HarmonicMetric
open ComplexFiberBundle.Geometry.HarmonicMetrics
open Bochner Sections
open scoped Manifold ContDiff Topology

attribute [local instance] structureAction tensorAction
attribute [local instance] comparisonReal comparisonTower comparisonManifold comparisonConnected
  comparisonMeasurable comparisonBorel comparisonSpace comparisonBorelSpace
  quotientMeasurable quotientBorel
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 320000

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K} (m : MatrixMetric L)
  (h : HilbertModel L.Y.model)

theorem einstein_iff_metric (l : ℝ) : m.Einstein h l ↔ m.EinsteinMetric l := by
  let _ := h.aligned
  exact (m.einsteinMetric_iff (LinearEquiv.refl ℂ L.Y.model) l).symm

theorem hasAction_of_einstein (l : ℝ) (hl : l ≠ 0) (ke : m.Einstein h l) : m.HasAction :=
  m.hasAction_of_einsteinMetric l hl ((m.einstein_iff_metric h l).mp ke)

theorem fano_einstein [Nonempty L.Y.carrier] [Nontrivial L.Y.model]
    {κ : SuspendedMetric.Tensor K.S}
    (hk : SuspendedMetric.Kahler K.S κ) (A : HiggsGerms.Sheets K)
    (l : ℝ) (hl : 0 < l) (ke : m.Einstein h l) (hn : 0 < Module.finrank ℂ K.S.model) :
    let X := m.matched (m.hasAction_of_einstein h l hl.ne' ke)
      ⟨hk.realForm,hk.realForm_isKahler⟩
    X.splitting.FanoSections hk.hermitian_form h (X.realization A) :=
  m.fano_kahler h (m.hasAction_of_einstein h l hl.ne' ke) hk A l hl ke hn

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric
