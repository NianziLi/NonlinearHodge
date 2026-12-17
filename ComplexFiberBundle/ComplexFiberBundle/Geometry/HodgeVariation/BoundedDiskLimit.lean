import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Set Metric Filter
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation

variable {ι : Type*} {p : Filter ι} [p.NeBot] {f : ι → ℂ → ℂ} {g : ℂ → ℂ}
  {z : ℂ} {M : ℝ}

/-- A common bound on a disk of radius 2r gives a common Lipschitz
estimate on the concentric disk of radius r. -/
private theorem disk_estimate {u : ℂ → ℂ} {x y : ℂ} {r : ℝ} (hr : 0 < r)
    (hu : ∀ t ∈ ball x (2*r), AnalyticAt ℂ u t ∧ ‖u t‖ ≤ M) (hy : y ∈ ball x r) :
    dist (u y) (u x) ≤ M/r * dist y x := by
  have hd : DifferentiableOn ℂ u (ball x (2*r)) :=
    fun t ht => (hu t ht).1.differentiableAt.differentiableWithinAt
  have hb (a : ℂ) (ha : a ∈ ball x r) : ‖deriv u a‖ ≤ M/r := by
    have hs : closedBall a r ⊆ ball x (2*r) :=
      closedBall_subset_ball' (by linarith only [mem_ball.mp ha])
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (hd.diffContOnCl_ball hs) (fun t ht => (hu t (hs (sphere_subset_closedBall ht))).2)
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_ball x r).norm_image_sub_le_of_norm_deriv_le
    (fun a ha => (hu a (ball_subset_ball (by linarith only [hr]) ha)).1.differentiableAt)
    hb (mem_ball_self hr) hy

/-- Pointwise convergence of eventually uniformly bounded holomorphic maps
on an open set is locally uniform, for arbitrary nontrivial filters. -/
private theorem uniform_from_bound {U : Set ℂ} (hU : IsOpen U)
    (hf : ∀ᶠ i in p, ∀ t ∈ U, AnalyticAt ℂ (f i) t ∧ ‖f i t‖ ≤ M)
    (hg : ∀ t ∈ U, Tendsto (fun i => f i t) p (𝓝 (g t))) :
    TendstoLocallyUniformlyOn f g p U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let r := R/2
  have hr : 0 < r := half_pos hR
  have h₁ : ball x (2*r) ⊆ U := by rwa [show 2*r = R by unfold r; ring]
  have h₂ : ball x r ⊆ U := (ball_subset_ball (by linarith only [hr] : r ≤ 2*r)).trans h₁
  have he : ∀ᶠ i in p, ∀ y ∈ ball x r, dist (f i y) (f i x) ≤ M/r * dist y x := by
    filter_upwards [hf] with i hi
    exact fun y hy => disk_estimate hr (fun t ht => hi t (h₁ ht)) hy
  have hl (y : ℂ) (hy : y ∈ ball x r) : dist (g y) (g x) ≤ M/r * dist y x :=
    le_of_tendsto ((hg y (h₂ hy)).dist (hg x hx)) (he.mono (fun _ hi => hi y hy))
  have hc : Continuous (fun y : ℂ => M/r * dist y x) :=
    continuous_const.mul (continuous_id.dist continuous_const)
  have hε' : 0 < ε/3 := by linarith
  have hn : {y : ℂ | M/r * dist y x < ε/3} ∈ 𝓝 x :=
    hc.continuousAt.preimage_mem_nhds
      (gt_mem_nhds (show M/r * dist x x < ε/3 by rw [dist_self,mul_zero]; exact hε'))
  refine ⟨ball x r ∩ {y : ℂ | M/r * dist y x < ε/3},
    mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds x hr) hn), ?_⟩
  filter_upwards [he, Metric.tendsto_nhds.mp (hg x hx) (ε/3) hε'] with i hi hi'
  rintro y ⟨hy,hy'⟩
  change M/r * dist y x < ε/3 at hy'
  have hi₁ := (hi y hy).trans_lt hy'
  rw [dist_comm] at hi₁ hi'
  exact (dist_triangle4 (g y) (g x) (f i x) (f i y)).trans_lt
    (by linarith only [(hl y hy).trans_lt hy', hi', hi₁])

/-- A bounded pointwise limit on the fixed coordinate disk is analytic.
The Cauchy estimate at the center uses the circle of radius 1/8. -/
theorem bounded_disk_limit
    (hf : ∀ᶠ i in p, ∀ t ∈ ball z (1/4), AnalyticAt ℂ (f i) t ∧ ‖f i t‖ ≤ M)
    (hg : ∀ t ∈ ball z (1/4), Tendsto (fun i => f i t) p (𝓝 (g t))) :
    AnalyticAt ℂ g z ∧ ‖deriv g z‖ ≤ 8 * M ∧ TendstoLocallyUniformlyOn f g p (ball z (1/4)) := by
  have hu := uniform_from_bound isOpen_ball hf hg
  have hd : DifferentiableOn ℂ g (ball z (1/4)) :=
    hu.differentiableOn (hf.mono fun _ hi t ht =>
      (hi t ht).1.differentiableAt.differentiableWithinAt) isOpen_ball
  have hs : closedBall z (1/8) ⊆ ball z (1/4) := closedBall_subset_ball (by norm_num)
  refine ⟨hd.analyticAt (ball_mem_nhds _ (by norm_num)), ?_, hu⟩
  have hb (t : ℂ) (ht : t ∈ sphere z (1/8)) : ‖g t‖ ≤ M := by
    have ht' := hs (sphere_subset_closedBall ht)
    exact le_of_tendsto (hg t ht').norm (hf.mono (fun _ hi => (hi t ht').2))
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
    (hd.diffContOnCl_ball hs) hb).trans_eq (by ring)

/-- The argument can also move towards the center of the disk. -/
theorem near_limit
    (hf : ∀ᶠ i in p, ∀ t ∈ ball z (1/4), AnalyticAt ℂ (f i) t ∧ ‖f i t‖ ≤ M)
    (hg : ∀ t ∈ ball z (1/4), Tendsto (fun i => f i t) p (𝓝 (g t)))
    {t : ι → ℂ} (ht : Tendsto t p (𝓝 z)) :
    Tendsto (fun i => f i (t i)) p (𝓝 (g z)) := by
  obtain ⟨ha, _, hu⟩ := bounded_disk_limit hf hg
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hz : z ∈ ball z (1/4) := mem_ball_self (by norm_num)
  obtain ⟨V,hV,h⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hu _ (half_pos hε) z hz
  rw [isOpen_ball.nhdsWithin_eq hz] at hV
  have hgt := ha.continuousAt.tendsto.comp ht
  filter_upwards [ht hV, h, Metric.tendsto_nhds.mp hgt _ (half_pos hε)] with i hi he hi'
  have h₁ := he (t i) hi
  rw [dist_comm] at h₁
  change dist (g (t i)) (g z) < ε/2 at hi'
  exact (dist_triangle _ (g (t i)) _).trans_lt (by linarith only [h₁,hi'])

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
