import ComplexFiberBundle.Geometry.HodgeVariation.BlockRegularMark
import ComplexFiberBundle.Geometry.HodgeVariation.OrientedMotion
import Mathlib.Topology.LocallyConstant.Basic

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

private theorem vertical (g : W × ℂ → ℂ) (w : W) (z : ℂ)
    (hd : DifferentiableAt ℝ g (w,z)) :
    HasFDerivAt (fun t => g (w,t))
      ((fderiv ℝ g (w,z)).comp (ContinuousLinearMap.inr ℝ W ℂ)) z := by
  have hc : HasFDerivAt (fun _ : ℂ => w) (0 : ℂ →L[ℝ] W) z := hasFDerivAt_const _ _
  exact hd.hasFDerivAt.comp z (f := fun t : ℂ => (w,t)) (hc.prodMk (hasFDerivAt_id (𝕜 := ℝ) z))

theorem vertical_positive {g : W × ℂ → ℂ} {w : W} {z : ℂ}
    (hd : ContDiffAt ℝ ∞ g (w,z)) (he : (fun t => g (w,t)) =ᶠ[𝓝 z] id) :
    ∀ᶠ v in 𝓝 w, DifferentiableAt ℝ (fun t => g (v,t)) z ∧
      0 < area (fderiv ℝ (fun t => g (v,t)) z 1) (fderiv ℝ (fun t => g (v,t)) z Complex.I) := by
  let V (q : W × ℂ) := area (fderiv ℝ g q (0,1)) (fderiv ℝ g q (0,Complex.I))
  have hf := hd.continuousAt_fderiv (by simp)
  have ha : Continuous (fun q : ℂ × ℂ => area q.1 q.2) := by unfold area; fun_prop
  have hv : ContinuousAt V (w,z) :=
    ha.continuousAt.comp (f := fun q => (fderiv ℝ g q (0,1),fderiv ℝ g q (0,Complex.I)))
      ((hf.clm_apply continuousAt_const).prodMk (hf.clm_apply continuousAt_const))
  have hp : 0 < V (w,z) := by
    have hf' := (vertical g w z (hd.differentiableAt (by simp))).congr_of_eventuallyEq he.symm
    change 0 < area (fderiv ℝ g (w,z) (0,1)) (fderiv ℝ g (w,z) (0,Complex.I))
    have h1 := DFunLike.congr_fun hf'.fderiv (1 : ℂ)
    have h2 := DFunLike.congr_fun hf'.fderiv Complex.I
    change fderiv ℝ id z 1 = fderiv ℝ g (w,z) (0,1) at h1
    change fderiv ℝ id z Complex.I = fderiv ℝ g (w,z) (0,Complex.I) at h2
    rw [← h1,← h2]
    simp [area]
  have ht : Tendsto (fun v : W => (v,z)) (𝓝 w) (𝓝 (w,z)) :=
    continuousAt_id.prodMk continuousAt_const
  have h₁ : ContDiffAt ℝ 1 g (w,z) := hd.of_le (by simp)
  filter_upwards [ht.eventually (h₁.eventually (by simp)),
    ht.eventually (hv.eventually (lt_mem_nhds hp))] with v hv₁ hv₂
  have h := vertical g v z (hv₁.differentiableAt (by simp))
  refine ⟨h.differentiableAt,?_⟩
  rw [h.fderiv]
  exact hv₂

variable (H : RelativeCharts B S) (b : B)
  [ChartedSpace SurfaceMarking.Plane S]

/-- Compare nearby fibers in a single relative chart, using the fixed
smooth marking to identify their points. -/
def compareChart (s : S) (x : W × ℂ) : ℂ :=
  (H.E (b,s) ((chartAt W b).symm x.1,((H.E (b,s)).symm (b.val,x.2)).2)).2

theorem compare_smooth (hs : H.Smooth) (s : S) :
    ContDiffAt ℝ ∞ (H.compareChart b s) (H.E (b,s) (b,s)) := by
  let p := (b,s)
  let e := H.E p
  let q := e p
  have hp := H.mem p
  have eq : q.1 = b.val := H.fst p p hp
  have he : (b.val,q.2) = q := Prod.ext eq.symm rfl
  have hi : (b.val,q.2) ∈ e.target := by rw [he]; exact e.map_source hp
  have hu : ((chartAt W b).symm q.1,(e.symm (b.val,q.2)).2) = p := by
    rw [he,eq,show e.symm q = p from e.left_inv hp]
    exact Prod.ext ((chartAt W b).left_inv (mem_chart_source W b)) rfl
  have hv : q.1 ∈ (chartAt W b).target := by
    rw [eq]
    exact (chartAt W b).map_source (mem_chart_source W b)
  have hU : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ (chartAt W b).symm q.1 :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt W b).open_target.mem_nhds hv)
  have h₁ : ContMDiffAt 𝓘(ℝ,W × ℂ) 𝓘(ℝ,W) ∞ (fun x => (chartAt W b).symm x.1) q :=
    hU.comp q (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst)
  have h₂ : ContMDiffAt 𝓘(ℝ,W × ℂ) 𝓘(ℝ,W × ℂ) ∞
      (fun x : W × ℂ => (b.val,x.2)) q :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.prodMk contDiffAt_snd)
  have h₃ := h₁.prodMk ((hs.2 p _ hi).snd.comp q h₂)
  have hb := hs.1 p ((chartAt W b).symm q.1,(e.symm (b.val,q.2)).2) (by rw [hu]; exact hp)
  exact (contMDiffAt_iff_contDiffAt.mp (hb.comp q h₃)).snd

omit [ChartedSpace SurfaceMarking.Plane S] in
theorem compare_center (s : S) :
    (fun t => H.compareChart b s (b.val,t)) =ᶠ[𝓝 (H.E (b,s) (b,s)).2] id := by
  let p := (b,s)
  let e := H.E p
  have he : (b.val,(e p).2) = e p := Prod.ext (H.fst p p (H.mem p)).symm rfl
  have ht : (b.val,(e p).2) ∈ e.target := by rw [he]; exact e.map_source (H.mem p)
  have hc : ContinuousAt (fun t : ℂ => (b.val,t)) (e p).2 :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [hc (e.open_target.mem_nhds ht)] with z hz
  change (e ((chartAt W b).symm b.val,(e.symm (b.val,z)).2)).2 = z
  have h : (chartAt W b).symm b.val = b := (chartAt W b).left_inv (mem_chart_source W b)
  rw [h,show (b,(e.symm (b.val,z)).2) = e.symm (b.val,z) from H.inv_point b p hz,
    e.right_inv hz]

end RelativeCharts
end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
