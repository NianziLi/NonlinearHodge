import ComplexFiberBundle.Geometry.HodgeVariation.MovingTotal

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

theorem area_transport (L : ℂ →L[ℝ] ℂ) (z w : ℂ) :
    area (L z) (L w) = area (L 1) (L Complex.I) * area z w := by
  have eq (a : ℂ) : L a = a.re • L 1 + a.im • L Complex.I := by
    rw [← L.map_smul,← L.map_smul,← L.map_add]
    exact congrArg L (by simp [Complex.real_smul])
  rw [eq z,eq w]
  simp only [area,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

def gauge (M : Cover D B κ) (i : κ) (b : B) (z : ℂ) := (M.F i (b,z)).2

def verticalArea (M : Cover D B κ) (i : κ) (q : B × ℂ) :=
  area ((fderiv ℝ (M.F i) q (0,1)).2) ((fderiv ℝ (M.F i) q (0,Complex.I)).2)

theorem gauge_smooth (i : κ) (b : B) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    ContDiffAt ℝ ∞ (M.gauge i b) z := by
  have h : ContDiffAt ℝ ∞ (fun w : ℂ => (b,w)) z := contDiffAt_const.prodMk contDiffAt_id
  exact ((DiskMotion.smooth (M.l i) (M.smooth i z hz) b).comp z (f := fun w : ℂ => (b,w)) h).snd

theorem gauge_area (i : κ) (b : B) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    area (fderiv ℝ (M.gauge i b) z 1) (fderiv ℝ (M.gauge i b) z Complex.I) =
      M.verticalArea i (b,z) := by
  have hc : HasFDerivAt (fun _ : ℂ => b) (0 : ℂ →L[ℝ] B) z := hasFDerivAt_const _ _
  have h := hc.prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have hf := ((DiskMotion.smooth (M.l i) (M.smooth i z hz) b).differentiableAt (by simp)).hasFDerivAt
  have hg := (hf.comp z (f := fun w : ℂ => (b,w)) h).snd
  have he : fderiv ℝ (M.gauge i b) z = _ := hg.fderiv
  rw [he]
  rfl

theorem vertical_pos_zero (i : κ) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    ∀ᶠ q in 𝓝 ((0:B),z), 0 < M.verticalArea i q := by
  have hd : ContinuousAt (fderiv ℝ (M.F i)) (0,z) :=
    (DiskMotion.smooth (M.l i) (M.smooth i z hz) 0).continuousAt_fderiv (by simp)
  have ha : Continuous (fun q : ℂ × ℂ => area q.1 q.2) := by unfold area; fun_prop
  have hv : ContinuousAt (M.verticalArea i) (0,z) :=
    ha.continuousAt.comp (f := fun q =>
      ((fderiv ℝ (M.F i) q (0,1)).2,(fderiv ℝ (M.F i) q (0,Complex.I)).2))
      ((hd.clm_apply continuousAt_const).snd.prodMk (hd.clm_apply continuousAt_const).snd)
  apply hv.eventually
  apply (isOpen_lt continuous_const continuous_id).mem_nhds
  change 0 < M.verticalArea i (0,z)
  unfold verticalArea F
  rw [(central_derivative (M.l i) (M.smooth i z hz)).fderiv]
  simp [shear,area]

def PreservesAreaSign (M : Cover D B κ) (b : B) : Prop :=
  ∀ i : κ, ∀ z ∈ ball (0:ℂ) (1/4), 0 < M.verticalArea i (b,z)

theorem near_origin [Fintype κ] (M : Cover D B κ) :
    ∀ᶠ b in 𝓝 (0:B), M.PreservesAreaSign b := by
  have hall (i : κ) : ∀ᶠ b in 𝓝 (0:B), ∀ z ∈ ball (0:ℂ) (1/4), 0 < M.verticalArea i (b,z) := by
    obtain ⟨U,hU,h0,hp⟩ := uniform_neighborhood
      (P := fun q => 0 < M.verticalArea i q) (isCompact_closedBall (0:ℂ) (1/4))
      (fun z hz => vertical_pos_zero i (closedBall_subset_ball (by norm_num) hz))
    filter_upwards [hU.mem_nhds h0] with b hb z hz
    exact hp b hb z (ball_subset_closedBall hz)
  exact eventually_all.mpr hall

namespace Embeddings
variable (T : M.Embeddings)

/-- Restrict the neighborhood while preserving all the original motion maps. -/
def shrink (U : Set B) (hU : IsOpen U) (h0 : 0 ∈ U) (hs : U ⊆ T.V) : M.Embeddings where
  V := U
  op := hU
  zero := h0
  e := T.e
  source := fun i => (Set.prod_mono hs Subset.rfl).trans (T.source i)
  eq := T.eq
  reg := T.reg

theorem small_ball [Fintype κ] :
    ∃ T' : M.Embeddings, T'.e = T.e ∧ T'.V ⊆ T.V ∧
      PathConnectedSpace T'.base ∧ ∀ b : T'.base, M.PreservesAreaSign b.val := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (T.op.mem_nhds T.zero) (M.near_origin))
  have h : (0:B) ∈ ball (0:B) r := mem_ball_self hr
  have hs' : ball (0:B) r ⊆ T.V := fun _ hx => (hs hx).1
  exact ⟨T.shrink _ isOpen_ball h hs',rfl,hs',
    isPathConnected_iff_pathConnectedSpace.mp ((convex_ball (0:B) r).isPathConnected ⟨0,h⟩),
    fun b => (hs b.property).2⟩

end Embeddings
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover
end
