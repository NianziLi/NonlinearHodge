import NonlinearBKNMorphism.Geometry.Correspondence.RechartEinstein
import NonlinearBKNMorphism.Geometry.Correspondence.FanoEinstein

/-!
# The Fano section theorem for arbitrary normed presentations

Use the same underlying fiber, group action and monodromy. Changing
the coordinate model to a Euclidean space permits the adjoints in the
linear harmonic equations to be formed with a standard inner product.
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
  quotientMeasurable quotientBorel
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 320000

variable {K : KahlerBase.{0}} (L : ReductiveOfKahlerType K)

def euclidean : EuclideanSpace ℂ (Fin (Module.finrank ℂ L.Y.model)) ≃L[ℂ] L.Y.model :=
  (standardFrame L).toContinuousLinearEquiv

abbrev standard := presentation L (euclidean L)

def hilbert : HilbertModel (standard L).Y.model :=
  ⟨(inferInstance : InnerProductSpace ℂ
    (EuclideanSpace ℂ (Fin (Module.finrank ℂ L.Y.model)))),rfl⟩

variable {L} (m : MatrixMetric L)

local notation "N" => matrix L (euclidean L) m

theorem euclidean_einstein (l : ℝ) (ke : m.EinsteinMetric l) :
    (N).Einstein (hilbert L) l :=
  ((N).einstein_iff_metric (hilbert L) l).mpr (einstein_transported L (euclidean L) m l ke)

variable [Nonempty L.Y.carrier] [Nontrivial L.Y.model]
local instance nonemptyStandard : Nonempty (standard L).Y.carrier :=
  Nonempty.map (forward L.Y (euclidean L)) inferInstance

local instance nontrivialStandard : Nontrivial (standard L).Y.model :=
  (model L.Y (euclidean L)).surjective.nontrivial

/-- No inner product, Hamiltonian action or local covering sheets are
required from the input presentation. The two flat morphisms are
mutually inverse over every base point. -/
theorem fano
    {κ : SuspendedMetric.Tensor K.S} (hk : SuspendedMetric.Kahler K.S κ)
    (l : ℝ) (hl : 0 < l) (ke : m.EinsteinMetric l) (hn : 0 < Module.finrank ℂ K.S.model) :
    let b := euclidean L
    let Z := (N).matched ((N).hasAction_of_einstein (hilbert L) l hl.ne'
      (euclidean_einstein m l ke)) ⟨hk.realForm,hk.realForm_isKahler⟩
    IsAdmissible (toModel L b) ∧ IsAdmissible (fromModel L b) ∧
    (∀ x : L.Total, (standard L).projection (totalEquiv L b x) = L.projection x) ∧
    ∀ A : HiggsGerms.Sheets K,
      Z.splitting.FanoSections hk.hermitian_form (hilbert L) (Z.realization A) :=
  ⟨(admissible L _).1,(admissible L _).2,totalEquiv_projection L _,fun A =>
    (N).fano_einstein (hilbert L) hk A l hl (euclidean_einstein m l ke) hn⟩

end NonlinearBKNMorphism.Rechart
