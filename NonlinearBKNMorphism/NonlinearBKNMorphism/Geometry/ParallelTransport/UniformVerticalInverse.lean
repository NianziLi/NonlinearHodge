import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalQuadraticApproximation
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue

/-! # A common domain for the inverse of a near-identity map

An upper bound d for the displacement gives a radius loss of d, even
if the Lipschitz constant of the displacement is only bounded by 1/2.
The argument includes the zero-dimensional case.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {d s r : ℝ} {h : E → E}

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem local_inverse_germ {f : E → E} {e g : OpenPartialHomeomorph E E}
    (he : ⇑e = f) (hg : ⇑g = f) {x : E} (hx : x ∈ e.source) (hy : x ∈ g.source) :
    ⇑e.symm =ᶠ[𝓝 (f x)] ⇑g.symm := by
  have hx' : f x ∈ e.target := by rw [← he]; exact e.map_source hx
  have h : e.symm (f x) ∈ g.source := by rwa [← he,e.left_inv hx]
  filter_upwards [e.open_target.mem_nhds hx',
    (e.symm.continuousAt hx').eventually (g.open_source.mem_nhds h)] with y h₁ h₂
  have hz : g (e.symm y) = y := by rw [hg,← he,e.right_inv h₁]
  exact (g.left_inv h₂).symm.trans (congrArg g.symm hz)

theorem uniform_inverse (hs : 0 ≤ s) (hd : 0 ≤ d) (hr : s+d < r)
    (hh : ∀ x, ‖x‖ ≤ r → ‖h x‖ ≤ d)
    (hl : ∀ x, ‖x‖ ≤ r → ∀ y, ‖y‖ ≤ r → ‖h x - h y‖ ≤ 1/2 * ‖x-y‖) :
    ∃ e : OpenPartialHomeomorph E E,
      (⇑e = fun x => x - h x) ∧ e.source = ball 0 r ∧
      closedBall 0 s ⊆ e.target ∧
      (∀ y ∈ e.target, ‖e.symm y - y‖ ≤ d) ∧
      ∀ y ∈ e.target, ∀ z ∈ e.target, ‖e.symm y - e.symm z‖ ≤ 2 * ‖y-z‖ := by
  let a : ℝ≥0 := ⟨1/2,by norm_num⟩
  have ha : a < 1 := by
    change (1:ℝ)/2 < 1
    norm_num
  have hr₀ := (add_nonneg hs hd).trans hr.le
  have inB {x : E} (hx : x ∈ ball (0:E) r) : ‖x‖ ≤ r :=
    (show ‖x‖ < r by rwa [mem_ball,dist_zero_right] at hx).le
  have inC {x : E} (hx : x ∈ closedBall (0:E) r) : ‖x‖ ≤ r := by
    rwa [mem_closedBall,dist_zero_right] at hx
  let f := fun x => x - h x
  let e₀ := ContinuousLinearEquiv.refl ℝ E
  have ap : ApproximatesLinearOn f (e₀ : E →L[ℝ] E) (ball 0 r) a := by
    intro x hx y hy
    change ‖x - h x - (y - h y) - (x-y)‖ ≤ (1:ℝ)/2 * ‖x-y‖
    rw [show x - h x - (y - h y) - (x-y) = -(h x - h y) by abel, norm_neg]
    exact hl x (inB hx) y (inB hy)
  have ah : Subsingleton E ∨ a < ‖(e₀.symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with he | he
    · exact Or.inl he
    · right
      change a < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
      simpa using ha
  let e := ap.toOpenPartialHomeomorph f (ball 0 r) ah isOpen_ball
  have eh {y : E} (hy : y ∈ e.target) : e.symm y - h (e.symm y) = y := e.right_inv hy
  refine ⟨e,rfl,rfl,?_,?_,?_⟩
  · intro y hy
    rw [mem_closedBall,dist_zero_right] at hy
    let T : E → E := fun x => y + h x
    have hT (x : E) (hx : x ∈ closedBall (0:E) r) : T x ∈ ball (0:E) r := by
      rw [mem_ball,dist_zero_right]
      exact ((norm_add_le _ _).trans (add_le_add hy (hh x (inC hx)))).trans_lt hr
    have hm : MapsTo T (closedBall 0 r) (closedBall 0 r) :=
      fun x hx => ball_subset_closedBall (hT x hx)
    have hc : ContractingWith a (hm.restrict T (closedBall 0 r) (closedBall 0 r)) := by
      refine ⟨ha,LipschitzWith.of_dist_le_mul ?_⟩
      intro x z
      change dist (y + h x) (y + h z) ≤ (1:ℝ)/2 * dist (x:E) (z:E)
      rw [dist_add_left,dist_eq_norm,dist_eq_norm]
      exact hl x (inC x.2) z (inC z.2)
    obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
      hm hc (mem_closedBall_self hr₀) (edist_ne_top _ _)
    have eq : y + h x = x := hfix
    have mem := hT x hx
    rw [show T x = x from hfix] at mem
    change y ∈ f '' ball 0 r
    exact ⟨x,mem,sub_eq_iff_eq_add.mpr eq.symm⟩
  · intro y hy
    rw [sub_eq_iff_eq_add.mp (eh hy),add_sub_cancel_left]
    exact hh _ (inB (e.map_target hy))
  · intro y hy z hz
    have bd := hl _ (inB (e.map_target hy)) _ (inB (e.map_target hz))
    have eq : e.symm y - e.symm z = y-z + (h (e.symm y) - h (e.symm z)) := by
      have h₁ := eh hy
      have h₂ := eh hz
      calc
        _ = (e.symm y - h (e.symm y)) - (e.symm z - h (e.symm z)) +
            (h (e.symm y) - h (e.symm z)) := by abel
        _ = _ := by rw [h₁,h₂]
    have he := norm_add_le (y-z) (h (e.symm y) - h (e.symm z))
    rw [← eq] at he
    linarith only [he,bd]

variable {n m : ℕ} {u : TotalModel n m → Coord m}

def corrected (u : TotalModel n m → Coord m) (x : TotalModel n m) := x.2 - u x

theorem vertical_uniform_inverse (hs : 0 ≤ s) (hd : 0 ≤ d) (hr : s+d < r)
    (hu : ContDiff ℝ ∞ u) (hb : ∀ x, ‖x‖ ≤ r → ‖u x‖ ≤ d)
    (hl : ∀ x, ‖x‖ ≤ r → ‖fderiv ℝ u x‖ ≤ 1/2) :
    ∃ e : OpenPartialHomeomorph (TotalModel n m) (TotalModel n m),
      (⇑e = over (corrected u)) ∧ e.source = ball 0 r ∧
      closedBall 0 s ⊆ e.target ∧
      (∀ y ∈ e.target, ‖e.symm y - y‖ ≤ d) ∧
      ∀ y ∈ e.target, ∀ z ∈ e.target, ‖e.symm y - e.symm z‖ ≤ 2 * ‖y-z‖ := by
  let h : TotalModel n m → TotalModel n m := fun x => (0,u x)
  have hh (x : TotalModel n m) (hx : ‖x‖ ≤ r) : ‖h x‖ ≤ d := by
    unfold h
    rw [norm_prod_le_iff,norm_zero]
    exact ⟨hd,hb x hx⟩
  have hm (x : TotalModel n m) (hx : x ∈ closedBall (0:TotalModel n m) r) :
      ‖fderiv ℝ u x‖ ≤ 1/2 :=
    hl x (by rwa [mem_closedBall,dist_zero_right] at hx)
  have hc (x : TotalModel n m) (hx : ‖x‖ ≤ r) (y : TotalModel n m) (hy : ‖y‖ ≤ r) :
      ‖h x - h y‖ ≤ 1/2 * ‖x-y‖ := by
    have bd := (convex_closedBall (0:TotalModel n m) r).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hu.differentiable (by simp) x) hm
      (show y ∈ closedBall (0:TotalModel n m) r by rwa [mem_closedBall,dist_zero_right])
      (show x ∈ closedBall (0:TotalModel n m) r by rwa [mem_closedBall,dist_zero_right])
    change ‖((0:Coord n)-0,u x - u y)‖ ≤ _
    rw [norm_prod_le_iff,sub_self,norm_zero]
    exact ⟨by positivity,bd⟩
  obtain ⟨e,eq,ht⟩ := uniform_inverse hs hd hr hh hc
  refine ⟨e,?_,ht⟩
  rw [eq]
  funext x
  change ((x.1 - (0 : Coord n)),x.2-u x) = (x.1,x.2-u x)
  rw [sub_zero]


end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
