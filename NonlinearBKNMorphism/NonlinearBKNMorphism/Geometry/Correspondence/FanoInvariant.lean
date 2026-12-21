import NonlinearBKNMorphism.Geometry.Correspondence.FanoAll
import NonlinearBKNMorphism.Geometry.Correspondence.MetricPolar
import NonlinearBKNMorphism.Geometry.Correspondence.RicciReturn

/-!
# The Fano criterion from an invariant Kähler–Einstein metric

Start with the compact group of any model metric supplied by the
reductivity hypothesis. An Einstein metric invariant under this group
cannot have additional stabilizers in the complex group. The proof
also applies when the group has an ineffective kernel.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open ProjectiveMonodromy RicciGenerator RicciVolume
attribute [local instance] structureAction tensorAction realModel realTower realManifold
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K} (m : MatrixMetric L)
    {g : SuspendedMetric.Tensor L.Y} (hg : SuspendedMetric.Kahler L.Y g)
    (hinv : m.group ≤ stabilizer L g)
    {l : ℝ} (hl : 0 < l) (ke : EinsteinFrame L g (standardFrame L) l)

include hg hinv hl ke in
theorem stabilizer_of_invariant : stabilizer L g = m.group := by
  apply le_antisymm _ hinv
  intro a ha
  obtain ⟨v,hv,k,rfl⟩ := m.polar a
  have hi : L.G.param 1 (Complex.I • v) ∈ stabilizer L g := by
    have h := (stabilizer L g).mul_mem ha ((stabilizer L g).inv_mem (hinv k.property))
    rwa [mul_inv_cancel_right] at h
  have hr (t : ℝ) : L.G.param 1 ((t : ℂ) • v) ∈ stabilizer L g :=
    hinv (L.G.real_exp_mem m.group m.compact v hv t)
  have hf (y : L.Y.carrier) : flow L v Complex.I y = y :=
    fixed_of_imaginary_return L g hg (standardFrame L) v hl ke
      (fun t => ratio_zero_of_isometry L g hg _ v (hr t))
      (ratio_zero_of_isometry L g hg _ v hi) y Complex.I
  refine m.group.mul_mem ?_ k.property
  change L.G.param 1 (Complex.I • v) ∈ (stabilizer L m.form : Set L.G.Points)
  rw [sameStabilizer]
  intro y u w
  change m.form.eval (flow L v Complex.I y,SuspendedMetric.jac L.Y (flow L v Complex.I) y u,
    SuspendedMetric.jac L.Y (flow L v Complex.I) y w) = _
  have he : flow L v Complex.I = id := funext hf
  rw [he,SuspendedMetric.jac_id]
  rfl

/-- Retain the given group and replace only the metric. -/
def ofInvariant (hg : SuspendedMetric.Kahler L.Y g)
    (hinv : m.group ≤ stabilizer L g)
    {l : ℝ} (hl : 0 < l) (ke : EinsteinFrame L g (standardFrame L) l) : MatrixMetric L where
  form := g
  kahler := hg
  compact := by rw [m.stabilizer_of_invariant hg hinv hl ke]; exact m.compact

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric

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
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 320000

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K} [Nonempty L.Y.carrier]

/-- Any compact-invariant Einstein metric of positive Einstein constant
suffices. The reference compact group may be taken from `matrixMetric L`. -/
theorem fano_invariant (m : MatrixMetric L)
    {κ : SuspendedMetric.Tensor K.S} (hk : SuspendedMetric.Kahler K.S κ)
    {g : SuspendedMetric.Tensor L.Y} (hg : SuspendedMetric.Kahler L.Y g)
    (hinv : m.group ≤ stabilizer L g)
    {l : ℝ} (hl : 0 < l) (ke : EinsteinFrame L g (standardFrame L) l) :
    let b := euclidean L
    let M := m.ofInvariant hg hinv hl ke
    let N := matrix L b M
    let Z := N.matched (N.hasAction_of_einstein (hilbert L) l hl.ne'
      (euclidean_einstein M l ke)) ⟨hk.realForm,hk.realForm_isKahler⟩
    IsAdmissible (toModel L b) ∧ IsAdmissible (fromModel L b) ∧
    (∀ x : L.Total, (standard L).projection (totalEquiv L b x) = L.projection x) ∧
    ∀ A : HiggsGerms.Sheets K,
      Z.splitting.FanoSections hk.hermitian_form (hilbert L) (Z.realization A) :=
  fano_all (m.ofInvariant hg hinv hl ke) hk l hl ke

end NonlinearBKNMorphism.Rechart
