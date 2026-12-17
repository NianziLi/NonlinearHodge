import ComplexFiberBundle.Geometry.HodgeVariation.BlockFiberCharts

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
open SurfaceMarking SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedPoints
open SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas SurfaceMarking.MarkedClassification
open DiskParametrix

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {B : Opens W} {S : Type*} [TopologicalSpace S]

set_option maxHeartbeats 2400000

namespace RelativeCharts
variable (H : RelativeCharts B S) (b : B)

theorem inclusion :
    letI := H.totalCharts
    letI := H.fiberCharts b
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,W × ℂ) 1
      (Subtype.val : Fiber (Prod.fst : B × S → B) b → B × S) := by
  let _ := H.totalCharts
  let _ := H.fiberCharts b
  intro x
  let e := H.fiberChart b x.val
  have h : ContDiffAt ℂ 1 (H.E x.val ∘ Subtype.val ∘ e.symm) (e x) := by
    have hf : ContDiffAt ℂ 1 (fun z : ℂ => (b.val,z)) (e x) := contDiffAt_const.prodMk contDiffAt_id
    apply hf.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds (e.map_source (H.mem x.val))] with z hz
    exact (H.pair b x.val (x := e.symm z) (e.map_target hz)).symm.trans
      (congrArg (Prod.mk b.val) (e.right_inv hz))
  exact contMDiffAt_iff.mpr ⟨continuous_subtype_val.continuousAt,h.contDiffWithinAt⟩

theorem restrict_coord (y : Fiber (Prod.fst : B × S → B) b) :
    letI := H.totalCharts
    letI := H.fiberCharts b
    ∃ h : B × S → ℂ, ContMDiffAt 𝓘(ℂ,W × ℂ) 𝓘(ℂ,ℂ) 1 h y.val ∧
      ∀ᶠ z in 𝓝 y, h z.val = chartAt ℂ y z := by
  let _ := H.totalCharts
  let _ := H.fiberCharts b
  let u := H.E y.val
  have hy := H.mem y.val
  refine ⟨Prod.snd ∘ u,?_,Eventually.of_forall (fun _ => rfl)⟩
  have hc : ContDiffAt ℂ 1 (Prod.snd ∘ u ∘ u.symm) (u y.val) := by
    apply contDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [u.open_target.mem_nhds (u.map_source hy)] with z hz
    exact congrArg Prod.snd (u.right_inv hz)
  exact contMDiffAt_iff.mpr ⟨(u.continuousAt hy).snd,hc.contDiffWithinAt⟩

variable [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S}

theorem marking_smooth (hs : H.Smooth) :
    letI := H.fiberCharts b
    ContMDiff 𝓘(ℝ,SurfaceMarking.Plane) 𝓘(ℝ,ℂ) ∞ (mark B S b) := by
  let _ := H.fiberCharts b
  intro x
  have hf : ContMDiffAt 𝓘(ℝ,SurfaceMarking.Plane)
      ((𝓘(ℝ,W)).prod (𝓘(ℝ,SurfaceMarking.Plane))) ∞ (fun y : S => (b,y)) x :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have h := (hs.1 (b,x) (b,x) (H.mem _)).comp x hf
  exact contMDiffAt_iff_target.mpr
    ⟨(mark B S b).continuous.continuousAt,(contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd).comp x h⟩

theorem marking_inverse (hs : H.Smooth) :
    letI := H.fiberCharts b
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceMarking.Plane) ∞ (mark B S b).symm := by
  let _ := H.fiberCharts b
  intro x
  let e := H.fiberChart b x.val
  have hf : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,W × ℂ) ∞ (fun w : ℂ => (b.val,w)) (e x) :=
    contMDiffAt_const.prodMk_space contMDiffAt_id
  have hi : (b.val,e x) ∈ (H.E x.val).target := e.map_source (H.mem x.val)
  have h := (hs.2 x.val _ hi).snd.comp (e x) hf
  exact contMDiffAt_iff_source.mpr h.contMDiffWithinAt

theorem total_smooth (hs : H.Smooth) :
    letI := H.totalCharts
    ContMDiff ((𝓘(ℝ,W)).prod (𝓘(ℝ,SurfaceMarking.Plane))) 𝓘(ℝ,W × ℂ) ∞
      (fun z : B × S => (mark B S z.1 z.2).val) := by
  let _ := H.totalCharts
  intro x
  exact contMDiffAt_iff_target.mpr ⟨continuousAt_id,hs.1 x x (H.mem x)⟩

theorem total_inverse (hs : H.Smooth) :
    letI := H.totalCharts
    ContMDiff 𝓘(ℝ,W × ℂ) 𝓘(ℝ,SurfaceMarking.Plane) ∞ (Prod.snd : B × S → S) := by
  let _ := H.totalCharts
  intro x
  exact contMDiffAt_iff_source.mpr (hs.2 x _ ((H.E x).map_source (H.mem x))).snd.contMDiffWithinAt

/-- The fixed product is a regular marked family whenever the relative
coordinates are real smooth in both directions and the markings preserve
the chosen orientation. -/
def regular_mark (hs : H.Smooth)
    (hd : letI := H.fiberCharts; ∀ t : B, DirectMark o (mark B S t)) :
    letI := H.totalCharts
    letI := H.fiberCharts
    RegularMark W (W × ℂ) o (mark B S) :=
  letI := H.totalCharts
  letI := H.fiberCharts
  ⟨hd,H.total_smooth hs,Prod.snd,fun _ _ => rfl,H.total_inverse hs,H.inclusion,H.restrict_coord⟩

end RelativeCharts
end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
