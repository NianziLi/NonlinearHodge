import ComplexFiberBundle.Geometry.Mabuchi.LocalRoofData
import ComplexFiberBundle.Geometry.Mabuchi.RegularizedHessian

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalRoof

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} {H f g q : E → ℝ} {x z : E} {R r : ℝ}

theorem Strict.sub_const (hf : Strict A f z) (a : ℝ) :
    Strict A (fun y => f y - a) z := by
  have he : fderiv ℝ (fun y => f y - a) = fderiv ℝ f :=
    funext fun _ => fderiv_sub_const a
  unfold Strict
  rw [he]
  exact hf

theorem Strict.congr (hf : Strict A f z) (he : g =ᶠ[𝓝 z] f) : Strict A g z := by
  unfold Strict
  rw [he.fderiv.fderiv_eq]
  exact hf

theorem Strict.regularized (hf : Strict A f z) (hg : Strict A g z)
    (hfs : ContDiffAt ℝ ∞ f z) (hgs : ContDiffAt ℝ ∞ g z) {δ : ℝ} (hδ : 0 < δ) :
    Strict A (fun y => smoothMax δ (f y) (g y)) z :=
  fun w hw => smoothMax_strict hδ hfs hgs w (Complex.I • w)
    (2 * A z w (Complex.I • w)) (hf w hw) (hg w hw)

theorem Candidate.smoothAt (hf : Candidate A H x R f) (hz : z ∈ ball x (4*R)) :
    ContDiffAt ℝ ∞ f z := hf.smooth.contDiffAt (isOpen_ball.mem_nhds hz)

/-- Lower the first argument by the smoothing radius to respect the
obstacle. This leaves the second candidate as a pointwise lower bound. -/
theorem Candidate.regularized (hf : Candidate A H x R f) (hg : Candidate A H x R g)
    {δ : ℝ} (hδ : 0 < δ) :
    Candidate A H x R (fun y => smoothMax δ (f y - δ) (g y)) := by
  constructor
  · intro y hy
    exact (smoothMax_contDiffAt δ ((hf.smoothAt hy).sub contDiffAt_const)
      (hg.smoothAt hy)).contDiffWithinAt
  · intro y hy
    exact ((hf.strict y hy).sub_const δ).regularized (hg.strict y hy)
      ((hf.smoothAt hy).sub contDiffAt_const) (hg.smoothAt hy) hδ
  · intro y hy
    exact (smoothMax_le hδ _ _).trans (max_le
      ((sub_add_cancel (f y) δ).le.trans (hf.le y hy)) (hg.le y hy))

/-- A single admissible function beats a continuous test strictly over
any compact set on which the local envelope beats it strictly. -/
theorem candidate_above_compact (hf : Candidate A H x R f)
    {K : Set E} (hK : IsCompact K) (hsub : K ⊆ ball x (4*R))
    (hq : Continuous q) (h : ∀ y ∈ K, q y < envelope A H x R y) :
    ∃ g, Candidate A H x R g ∧ ∀ y ∈ K, q y < g y := by
  classical
  choose F hF hgt using fun y : K => exists_candidate_gt hf (h y.val y.property)
  let δ := fun y : K => (F y y.val - q y.val) / 2
  have hd (y : K) : 0 < δ y := half_pos (sub_pos.mpr (hgt y))
  let U := fun i : K => interior {y : E | q y < F i y - δ i}
  have hU (i : K) : IsOpen (U i) := isOpen_interior
  have hc : K ⊆ ⋃ i, U i := by
    intro y hy
    let i : K := ⟨y,hy⟩
    refine mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hs : ContinuousAt (fun w => F i w - δ i) y :=
      ((hF i).smoothAt (hsub hy)).continuousAt.sub continuousAt_const
    have hi : q y < F i y - δ i := by
      change q i.val < F i i.val - (F i i.val - q i.val)/2
      linarith only [hgt i]
    exact hq.continuousAt.eventually_lt hs hi
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hU hc
  have combine (t : Finset K) :
      ∃ g, Candidate A H x R g ∧ ∀ i ∈ t, ∀ y ∈ U i, q y < g y := by
    induction t using Finset.induction_on with
    | empty => exact ⟨f,hf,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨g,hg,ha⟩ := ih
      refine ⟨_,(hF i).regularized hg (hd i),?_⟩
      intro j hj y hy
      have hb := (smoothMax_bound (hd i) (F i y - δ i) (g y)).1
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact lt_of_lt_of_le (interior_subset hy) ((le_max_left _ _).trans hb)
      · exact (ha j hj y hy).trans_le ((le_max_right _ _).trans hb)
  obtain ⟨g,hg,ha⟩ := combine s
  refine ⟨g,hg,?_⟩
  intro y hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hy)
  obtain ⟨hi',hy'⟩ := mem_iUnion.mp hi
  exact ha i hi' y hy'

end ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
end
