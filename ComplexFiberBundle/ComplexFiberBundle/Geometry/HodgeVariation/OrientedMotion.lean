import ComplexFiberBundle.Geometry.HodgeVariation.PositiveMotion

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover
open SurfaceMarking SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedPoints
open SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ : Type} {D : CurveDisks X ι} {M : Cover D B κ} {S : Type*} [TopologicalSpace S]

set_option maxHeartbeats 2400000


open Metric

def frameArea (f : SurfaceMarking.Plane → ℂ) :=
  area (fderiv ℝ f 0 (1,0)) (fderiv ℝ f 0 (0,1))

theorem framePositive {f g : SurfaceMarking.Plane → ℂ} {w : ℂ → ℂ}
    (hf : ContDiffAt ℝ ∞ f 0) (hw : AnalyticAt ℂ w (f 0))
    (heq : g =ᶠ[𝓝 0] w ∘ f) (hg : 0 < frameArea g) : 0 < frameArea f := by
  have hd := ((hw.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp 0
    (hf.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq heq
  unfold frameArea at hg
  rw [hd.fderiv] at hg
  change 0 < area ((fderiv ℝ f 0 (1,0)) * deriv w (f 0))
    ((fderiv ℝ f 0 (0,1)) * deriv w (f 0)) at hg
  rw [area_mul] at hg
  exact pos_of_mul_pos_right hg (Complex.normSq_nonneg _)

theorem positive_largeCoordinate (d : LargeCoordinate X) {p : SurfaceMarking.Plane → X}
    (hp : ContMDiffAt 𝓘(ℝ,SurfaceMarking.Plane) 𝓘(ℝ,ℂ) ∞ p 0) (hx : p 0 ∈ d.e.source) :
    ContDiffAt ℝ ∞ (d.e ∘ p) 0 ∧
      (0 < frameArea (d.e ∘ p) ↔ PositiveGerm complexFrames p) := by
  let e := chartAt ℂ (p 0)
  have hd : ContDiffAt ℝ ∞ (e ∘ p) 0 := (contMDiffAt_iff_target.mp hp).2.contDiffAt
  have heq : d.e ∘ p =ᶠ[𝓝 0] (d.e ∘ e.symm) ∘ (e ∘ p) := by
    filter_upwards [hp.continuousAt (e.open_source.mem_nhds (mem_chart_source ℂ (p 0)))]
      with z hz
    exact congrArg d.e (e.left_inv hz).symm
  have heq' : e ∘ p =ᶠ[𝓝 0] (e ∘ d.e.symm) ∘ (d.e ∘ p) := by
    filter_upwards [hp.continuousAt (d.e.open_source.mem_nhds hx)] with z hz
    exact congrArg e (d.e.left_inv hz).symm
  have hf : ContDiffAt ℝ ∞ (d.e ∘ p) 0 :=
    (((d.forward (p 0) hx).contDiffAt.restrict_scalars ℝ).comp 0
      (f := e ∘ p) hd).congr_of_eventuallyEq heq
  exact ⟨hf,framePositive hd (d.forward (p 0) hx) heq,
    framePositive hf (d.inverse (p 0) hx) heq'⟩

theorem gauge_positive (i : κ) {b : B} (hb : M.PreservesAreaSign b) {f : SurfaceMarking.Plane → ℂ}
    (hf : ContDiffAt ℝ ∞ f 0) (h₀ : f 0 ∈ ball (0:ℂ) (1/4)) :
    0 < frameArea (M.gauge i b ∘ f) ↔ 0 < frameArea f := by
  have h : f 0 ∈ ball (0:ℂ) 1 := ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1) h₀
  have hd := ((gauge_smooth (M := M) i b h).differentiableAt (by simp)).hasFDerivAt.comp 0
    (hf.differentiableAt (by simp)).hasFDerivAt
  unfold frameArea
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,area_transport,
    gauge_area i b h]
  exact mul_pos_iff_of_pos_left (hb i _ h₀)

namespace Embeddings
variable (T : M.Embeddings)

theorem fiber_formula (i : κ) (b : T.base) (x : X) :
    T.fiberChart i b (T.includeFiber b x) = M.gauge i b.val (D.e (M.index i) x) := by
  change (T.chart i (b.val,x)).2 = _
  rw [T.formula]
  rfl

theorem include_smooth (b : T.base) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (T.includeFiber b) := by
  intro x
  let i := M.pick x
  let d := D.d (M.index i)
  have hx : x ∈ d.inner (1/4) := M.incl i (M.pick_mem x)
  have h : d.e x ∈ ball (0:ℂ) 1 := ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1)
    (show d.e x ∈ ball (0:ℂ) (1/4) from hx.2)
  have ha : ContDiffAt ℝ ∞ (d.e ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    (d.forward _ hx.1).contDiffAt.restrict_scalars ℝ
  have hg : ContDiffAt ℝ ∞ (M.gauge i b.val) ((d.e ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) := by
    rw [Function.comp_apply,(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    exact gauge_smooth i b.val h
  have hr : ContDiffAt ℝ ∞ (T.fiberChart i b ∘ T.includeFiber b ∘ (chartAt ℂ x).symm)
      (chartAt ℂ x x) := by
    apply (hg.comp _ ha).congr_of_eventuallyEq
    exact Eventually.of_forall fun z => T.fiber_formula i b ((chartAt ℂ x).symm z)
  exact contMDiffAt_iff.mpr ⟨(T.includeFiber b).continuous.continuousAt,hr.contDiffWithinAt⟩

theorem include_inverse_smooth [CompleteSpace B] (b : T.base) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (T.includeFiber b).symm := by
  intro y
  let x := y.val.2
  let i := M.pick x
  let d := D.d (M.index i)
  let z := T.fiberChart i b y
  have hx : x ∈ M.U i := M.pick_mem x
  have hf : ContDiffAt ℝ ∞ (fun w : ℂ => (b.val,w)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  have hg : ContDiffAt ℝ ∞ (T.e i).symm (b.val,z) := by
    change ContDiffAt ℝ ∞ _ (b.val,(T.chart i (b.val,x)).2)
    rw [T.chart_pair]
    exact T.chart_inverse_smooth i b.property hx
  let f := fun w : ℂ => ((T.e i).symm (b.val,w)).2
  have he : f z = d.e x := by
    change ((T.e i).symm (b.val,(T.chart i (b.val,x)).2)).2 = _
    rw [T.chart_pair]
    exact congrArg Prod.snd ((T.e i).left_inv (T.point_mem i b.property hx))
  have hd : ContDiffAt ℝ ∞ (chartAt ℂ x ∘ d.e.symm) (f z) := by
    rw [he]
    exact (d.inverse x (M.incl i hx).1).contDiffAt.restrict_scalars ℝ
  have hr := hd.comp z (f := f) (hg.comp z (f := fun w : ℂ => (b.val,w)) hf).snd
  exact contMDiffAt_iff.mpr ⟨(T.includeFiber b).symm.continuous.continuousAt,hr.contDiffWithinAt⟩

end Embeddings
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover
end
