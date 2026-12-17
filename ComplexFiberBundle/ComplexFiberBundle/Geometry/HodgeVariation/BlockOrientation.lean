import ComplexFiberBundle.Geometry.HodgeVariation.BlockCompareChart
import ComplexFiberBundle.Geometry.HodgeVariation.BlockRegularTrial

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

open DiskParametrix.DiskMotion.Cover

namespace RelativeCharts
variable (H : RelativeCharts B S) (b : B)
  [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S}

/-- The sign of a fixed pair of real tangent vectors in any relative
coordinate equals its sign in the selected complex chart of the fiber. -/
theorem frame_sign (hs : H.Smooth) {p : SurfaceMarking.Plane → S}
    (hp : ContMDiffAt 𝓘(ℝ,SurfaceMarking.Plane) 𝓘(ℝ,SurfaceMarking.Plane) ∞ p 0)
    (q : B × S) (hq : (b,p 0) ∈ (H.E q).source) :
    letI := H.fiberCharts b
    0 < frameArea (fun z => (H.E q (b,p z)).2) ↔
      PositiveGerm complexFrames (fun z => mark B S b (p z)) := by
  let _ := H.fiberCharts b
  let m := mark B S b ∘ p
  let e := chartAt ℂ (m 0)
  let d := H.fiberChart b q
  have hm := (H.marking_smooth b hs _).comp 0 hp
  have hd : ContDiffAt ℝ ∞ (e ∘ m) 0 := (contMDiffAt_iff_target.mp hm).2.contDiffAt
  have ha := H.adapted b q (m 0) hq
  have heu : d ∘ m =ᶠ[𝓝 0] (d ∘ e.symm) ∘ (e ∘ m) := by
    filter_upwards [hm.continuousAt (e.open_source.mem_nhds (mem_chart_source ℂ (m 0)))]
      with z hz
    exact congrArg d (e.left_inv hz).symm
  have hed : e ∘ m =ᶠ[𝓝 0] (e ∘ d.symm) ∘ (d ∘ m) := by
    filter_upwards [hm.continuousAt (d.open_source.mem_nhds ha.1)] with z hz
    exact congrArg e (d.left_inv hz).symm
  have hf : ContDiffAt ℝ ∞ (d ∘ m) 0 :=
    ((ha.2.2.contDiffAt.restrict_scalars ℝ).comp 0
      (f := e ∘ m) hd).congr_of_eventuallyEq heu
  exact ⟨framePositive hd ha.2.2 heu,framePositive hf ha.2.1 hed⟩

def positive (p : SurfaceMarking.Plane → S) (t : B) : Prop :=
  letI := H.fiberCharts t
  PositiveGerm complexFrames (fun z => mark B S t (p z))

theorem positive_locally (hs : H.Smooth) {p : SurfaceMarking.Plane → S}
    (hp : ContMDiffAt 𝓘(ℝ,SurfaceMarking.Plane) 𝓘(ℝ,SurfaceMarking.Plane) ∞ p 0) :
    IsLocallyConstant (H.positive p) := by
  let _ := H.fiberCharts
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  let q := (t,p 0)
  let e := H.E q
  let g := H.compareChart t (p 0)
  let z := (e q).2
  let f := fun a => (e (t,p a)).2
  have he : e q = (t.val,z) := Prod.ext (H.fst q q (H.mem q)) rfl
  have hg : ContDiffAt ℝ ∞ g (t.val,z) := by
    rw [← he]
    exact H.compare_smooth t hs (p 0)
  have hf : ContDiffAt ℝ ∞ f 0 := by
    have hm := (H.marking_smooth t hs _).comp 0 hp
    exact (contMDiffAt_iff_target.mp hm).2.contDiffAt
  have hc : ContinuousAt (fun v : B => (v,p 0)) t :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hc (e.open_source.mem_nhds (H.mem q)),
    continuous_subtype_val.continuousAt.eventually (vertical_positive hg (H.compare_center t (p 0)))]
    with v hv hh
  apply propext
  change PositiveGerm complexFrames (fun a => mark B S v (p a)) ↔
    PositiveGerm complexFrames (fun a => mark B S t (p a))
  rw [← H.frame_sign v hs hp q hv, ← H.frame_sign t hs hp q (H.mem q)]
  have h := (hh.1.hasFDerivAt.comp 0 (f := f) (hf.differentiableAt (by simp)).hasFDerivAt)
  have heq : (fun a => (H.E q (v,p a)).2) =ᶠ[𝓝 0] (fun w => g (v.val,w)) ∘ f := by
    have h₀ : ContinuousAt (fun a => (t,p a)) 0 := continuousAt_const.prodMk hp.continuousAt
    filter_upwards [h₀ (e.open_source.mem_nhds (H.mem q))] with a ha
    have hu : (t.val,(e (t,p a)).2) = e (t,p a) := Prod.ext (H.fst q _ ha).symm rfl
    have hv' : (chartAt W t).symm v.val = v :=
      (chartAt W t).left_inv (show v ∈ (chartAt W t).source from ⟨trivial,trivial⟩)
    change (e (v,p a)).2 =
      (e ((chartAt W t).symm v.val,(e.symm (t.val,(e (t,p a)).2)).2)).2
    rw [hu,e.left_inv ha,hv']
  unfold frameArea
  rw [(h.congr_of_eventuallyEq heq).fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,area_transport]
  exact mul_pos_iff_of_pos_left hh.2

theorem direct [PreconnectedSpace B] (hs : H.Smooth)
    (h₀ : letI := H.fiberCharts b; DirectMark o (mark B S b)) :
    letI := H.fiberCharts
    ∀ t : B, DirectMark o (mark B S t) := by
  let _ := H.fiberCharts
  intro t
  refine ⟨H.marking_smooth t hs,H.marking_inverse t hs,?_⟩
  intro p hp
  have he := (H.positive_locally hs hp).apply_eq_of_preconnectedSpace t b
  exact (iff_of_eq he).trans (h₀.preserves p hp)

/-- The orientation fixed on one fiber extends to the connected family. -/
def regular_of_center [PreconnectedSpace B] (hs : H.Smooth)
    (h₀ : letI := H.fiberCharts b; DirectMark o (mark B S b)) :
    letI := H.totalCharts
    letI := H.fiberCharts
    RegularMark W (W × ℂ) o (mark B S) :=
  H.regular_mark hs (H.direct b hs h₀)

/-- A marked biholomorphism identifies the prescribed orientation at the center. -/
theorem center_direct (hs : H.Smooth)
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {m : S ≃ₜ X} (hm : DirectMark o m)
    (f : Fiber (Prod.fst : B × S → B) b ≃ₜ X)
    (hf : letI := H.fiberCharts b; HolomorphicMap f)
    (hi : letI := H.fiberCharts b; HolomorphicMap f.symm)
    (he : ∀ s, f (mark B S b s) = m s) :
    letI := H.fiberCharts b
    DirectMark o (mark B S b) := by
  let _ := H.fiberCharts b
  refine ⟨H.marking_smooth b hs,H.marking_inverse b hs,?_⟩
  intro p hp
  have heq : (fun z => f ((mark B S b ∘ p) z)) = (fun z => m (p z)) := funext fun z => he (p z)
  have ha := preserves_positive (f := f) hf hi ((H.marking_smooth b hs _).comp 0 hp)
  rw [heq] at ha
  exact ha.symm.trans (hm.preserves p hp)

/-- Obtain the regular marking directly from one marked central isomorphism. -/
def regular_of_iso [PreconnectedSpace B] (hs : H.Smooth)
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {m : S ≃ₜ X} (hm : DirectMark o m)
    (f : Fiber (Prod.fst : B × S → B) b ≃ₜ X)
    (hf : letI := H.fiberCharts b; HolomorphicMap f)
    (hi : letI := H.fiberCharts b; HolomorphicMap f.symm)
    (he : ∀ s, f (mark B S b s) = m s) :
    letI := H.totalCharts
    letI := H.fiberCharts
    RegularMark W (W × ℂ) o (mark B S) :=
  H.regular_of_center b hs (H.center_direct b hs hm f hf hi he)

/-- The relative coordinates on the fixed differentiable product give all
the regularity required by the marked classification theorem. -/
theorem regular [FiniteDimensional ℂ W] [PreconnectedSpace B] [CompactSpace S]
    (hs : H.Smooth) (h₀ : letI := H.fiberCharts b; DirectMark o (mark B S b)) :
    letI := H.totalCharts
    letI := H.fiberCharts
    IsManifold 𝓘(ℂ,W × ℂ) 1 (B × S) ∧
    ContMDiff 𝓘(ℂ,W × ℂ) 𝓘(ℂ,W) 1 (Prod.fst : B × S → B) ∧
    (∀ t, ComplexAtlas (Fiber (Prod.fst : B × S → B) t)) ∧
    Nonempty (RegularMark W (W × ℂ) o (mark B S)) ∧
    (∀ t, RegularTrial W (W × ℂ) (Prod.fst : B × S → B) t) := by
  let _ := H.totalCharts
  let _ := H.fiberCharts
  let _ := FiniteDimensional.completeSpace ℂ W
  exact ⟨H.total_manifold,H.projection_holomorphic,H.fiber_atlas,
    ⟨H.regular_of_center b hs h₀⟩,fun t => H.regular_trial t⟩

end RelativeCharts
end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
