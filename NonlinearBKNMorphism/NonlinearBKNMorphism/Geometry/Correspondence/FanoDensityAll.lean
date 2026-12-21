import NonlinearBKNMorphism.Geometry.Correspondence.FanoAll
import NonlinearBKNMorphism.Geometry.Correspondence.DensityAction
import NonlinearBKNMorphism.Geometry.Correspondence.RechartDensity
import NonlinearBKNMorphism.Geometry.Correspondence.DensityQuotient
import NonlinearBKNMorphism.Geometry.Correspondence.DensityRealization

/-!
# The Fano section theorem from an invariant metric on the anticanonical line

The determinant metric can be independent of the fiber volume. The
flat monodromy, harmonic splitting, complex realization and vertical
degree are all derived from the positive curvature of this line.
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


namespace MatrixMetric

attribute [local instance] structureAction tensorAction realModel realTower realManifold

variable (m : MatrixMetric L) (h : HilbertModel L.Y.model)

theorem fano_density_realized (r : m.SmoothReduction) (hr : r.Harmonic)
    (X : Realization (r.splitting hr).reduction) (hX : X.Smooth)
    {κ : SuspendedMetric.Tensor K.S} (hk : SuspendedMetric.Kahler K.S κ)
    (w : L.Y.carrier → ℝ) (hw : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ w)
    (hi : ∀ k : m.group, ∀ y, w (L.act k.val y) = w y) {l : ℝ} (hl : 0 < l)
    (ke : let _ := h.aligned; RicciVolume.PositiveDensity L m.form w (LinearEquiv.refl ℂ _) l) :
    (r.splitting hr).FanoSections hk.hermitian_form h X := by
  by_cases hn : Module.finrank ℂ B = 0
  · exact (r.splitting hr).fano_zero_sections hk.hermitian_form h X hX (.inl hn)
  rcases subsingleton_or_nontrivial V with hv|hv
  · exact (r.splitting hr).fano_zero_sections hk.hermitian_form h X hX (.inr hv)
  obtain ⟨C,hC⟩ := X.exists_dolbeault_cover hX
  let _ : Nontrivial (r.splitting hr).model := hv
  exact (r.splitting hr).fano_density_sections hk.hermitian_form hk.closedTwo h X C hC
    (r.descend w) (r.descend_smooth w hw hi) (r.descend_horizontal w hw hi)
    (r.descend_generator w hw hi hr) l hl (m.density_on_quotient h r hr w hi l ke C hC)
    (Nat.pos_of_ne_zero hn)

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

attribute [local instance] realModel realTower realManifold

omit [Nonempty L.Y.carrier] in
theorem euclidean_action (r : L.Y.carrier → ℝ)
    (hr : ContMDiff 𝓘(ℝ,L.Y.model) 𝓘(ℝ,ℝ) ∞ r)
    (hi : ∀ k : m.group, ∀ y, r (L.act k.val y) = r y)
    {l : ℝ} (hl : 0 < l) (ke : PositiveDensity L m.form r (standardFrame L) l) :
    (matrix L (euclidean L) m).HasAction := by
  let _ := (hilbert L).aligned
  exact (matrix L (euclidean L) m).hasAction_of_density (r ∘ back L.Y (euclidean L))
    (correction_smooth L (euclidean L) r hr) (correction_invariant L (euclidean L) m r hi)
    (LinearEquiv.refl ℂ _) hl.ne' (euclidean_density m r hr ke)

/-- The same harmonic reduction works for all local choices realizing
the Higgs bundle. No dimension restrictions are required. -/
theorem fano_density_all [CompactSpace L.Y.carrier]
    {κ : SuspendedMetric.Tensor K.S} (hk : SuspendedMetric.Kahler K.S κ)
    {g : SuspendedMetric.Tensor L.Y} (hg : SuspendedMetric.Kahler L.Y g)
    (hinv : m.group ≤ stabilizer L g)
    (w : L.Y.carrier → ℝ) (hw : ContMDiff 𝓘(ℝ,L.Y.model) 𝓘(ℝ,ℝ) ∞ w)
    (hi : ∀ k : m.group, ∀ y, w (L.act k.val y) = w y)
    {l : ℝ} (hl : 0 < l) (ke : PositiveDensity L g w (standardFrame L) l) :
    let b := euclidean L
    let M := m.fromDensity hg hinv w hw hi (standardFrame L) hl ke
    let hi' := m.fromDensity_invariant hg hinv w hw hi (standardFrame L) hl ke
    let Z := (matrix L b M).matched (euclidean_action M w hw hi' hl ke)
      ⟨hk.realForm,hk.realForm_isKahler⟩
    IsAdmissible (toModel L b) ∧ IsAdmissible (fromModel L b) ∧
    (∀ x : L.Total, (standard L).projection (totalEquiv L b x) = L.projection x) ∧
    ∀ A : HiggsGerms.Sheets K,
      Z.splitting.FanoSections hk.hermitian_form (hilbert L) (Z.realization A) := by
  let b := euclidean L
  let M := m.fromDensity hg hinv w hw hi (standardFrame L) hl ke
  have hi' := m.fromDensity_invariant hg hinv w hw hi (standardFrame L) hl ke
  let Z := (matrix L b M).matched (euclidean_action M w hw hi' hl ke)
    ⟨hk.realForm,hk.realForm_isKahler⟩
  refine ⟨(admissible L _).1,(admissible L _).2,totalEquiv_projection L _,fun A => ?_⟩
  exact (matrix L b M).fano_density_realized (hilbert L) Z.r Z.harmonic
    (Z.realization A) (Z.smooth A) hk (w ∘ back L.Y b)
    (correction_smooth L b w hw) (correction_invariant L b M w hi') hl
    (euclidean_density M w hw ke)

end NonlinearBKNMorphism.Rechart
