import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Filter Set Metric Topology
open scoped RealInnerProductSpace

/-!
# A local maximum principle for the Hermitian Laplacian

The coefficients need only be continuous. At a nearest point x of the
maximum set to a point z of its complement, we perturb by a quadratic
barrier. It has strictly positive trace near x, since the directions
span. Its restriction to the maximum set has a strict local maximum at
x. A compact boundary argument then contradicts the one-variable
second derivative test at the perturbed interior maximum.
-/

namespace NonlinearBKNMorphism.Vanishing
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The second derivative on a real affine line, with no factorial. -/
def second (f : E → ℝ) (x v : E) : ℝ :=
  deriv (deriv (fun t : ℝ => f (x + t • v))) 0

theorem second_nonpos {f : E → ℝ} {x : E} (hf : ContinuousAt f x)
    (hx : IsLocalMax f x) (v : E) : second f x v ≤ 0 := by
  let g := fun t : ℝ => f (x + t • v)
  have h : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa [ContinuousAt] using (show Continuous (fun t : ℝ => x + t • v) by fun_prop).continuousAt
      (x := (0 : ℝ))
  have hg : IsLocalMax g 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), f (x + t • v) ≤ f (x + (0 : ℝ) • v)
    simpa using h.eventually (show ∀ᶠ y in 𝓝 x, f y ≤ f x from hx)
  by_contra! hp
  have hgc : ContinuousAt g 0 := by
    simpa [ContinuousAt, g,Function.comp_def] using hf.tendsto.comp h
  have hmin : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos hp hg.deriv_eq_zero hgc
  have hc : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [show ∀ᶠ t in 𝓝 0, g t ≤ g 0 from hg,
      show ∀ᶠ t in 𝓝 0, g 0 ≤ g t from hmin] with t ht ht' using le_antisymm ht ht'
  have hz : deriv (deriv g) 0 = 0 := by simpa using hc.deriv.deriv_eq
  exact hp.ne' hz

/-- Quadratic barrier at a point of contact, with outward radial vector w. -/
private def barrier (x w : E) (k : ℝ) (y : E) : ℝ :=
  -⟪w, y - x⟫ + k * ⟪w, y - x⟫ ^ 2 - 2 * ‖y - x‖ ^ 2

private theorem barrier_line (x w : E) (k : ℝ) (y v : E) :
    ∃ a b : ℝ, ∀ t : ℝ,
    barrier x w k (y + t • v) = a + b * t + (k * ⟪w, v⟫ ^ 2 - 2 * ‖v‖ ^ 2) * t ^ 2 := by
  refine ⟨barrier x w k y, -⟪w, v⟫ + 2 * k * ⟪w, y - x⟫ * ⟪w, v⟫ - 4 * ⟪y - x, v⟫, ?_⟩
  intro t
  simp only [barrier, add_sub_right_comm y _ x, inner_add_right, norm_add_sq_real,
    real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

private theorem quadratic_second {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (ε a b c : ℝ) :
    deriv (deriv (fun t : ℝ => f t + ε * (a + b * t + c * t ^ 2))) 0 =
      deriv (deriv f) 0 + ε * (2 * c) := by
  have h : (deriv (fun t : ℝ => f t + ε * (a + b * t + c * t ^ 2))) =ᶠ[𝓝 0]
      fun t => deriv f t + ε * (b + c * (2 * t)) := by
    filter_upwards [hf.eventually (by simp)] with t ht
    have h₁ := (ht.differentiableAt (by norm_num)).hasDerivAt
    have h₂ := (((hasDerivAt_const t a).add ((hasDerivAt_id' t).const_mul b)).add
      (((hasDerivAt_id' t).pow 2).const_mul c)).const_mul ε
    simpa using! (h₁.add h₂).deriv
  rw [h.deriv_eq]
  have h₁ := (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₂ := ((hasDerivAt_const (0 : ℝ) b).add
    (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_mul c)).const_mul ε
  simpa [mul_comm] using! (h₁.hasDerivAt.add h₂).deriv

variable [Fintype ι]

private theorem strict_barrier {f : E → ℝ} (x w y : E) (v : ι → E) (k : ℝ)
    (hf : ContDiffAt ℝ 2 f y)
    (hs : 0 ≤ ∑ i, second f y (v i))
    (hv : 0 < ∑ i, (k * ⟪w, v i⟫ ^ 2 - 2 * ‖v i‖ ^ 2))
    {ε : ℝ} (hε : 0 < ε) :
    ¬ IsLocalMax (fun z => f z + ε * barrier x w k z) y := by
  intro hm
  have hc : ContinuousAt (fun z => f z + ε * barrier x w k z) y := by
    have hb : Continuous (barrier x w k) := by unfold barrier; fun_prop
    exact hf.continuousAt.add (continuousAt_const.mul hb.continuousAt)
  have h (i : ι) :
      second f y (v i) + ε * (2 * (k * ⟪w, v i⟫ ^ 2 - 2 * ‖v i‖ ^ 2)) ≤ 0 := by
    obtain ⟨a, b, he⟩ := barrier_line x w k y (v i)
    have hh := second_nonpos hc hm (v i)
    have hd : ContDiffAt ℝ 2 (fun t : ℝ => f (y + t • v i)) 0 := by
      apply ContDiffAt.comp (f := fun t : ℝ => y + t • v i)
      · simpa using hf
      · fun_prop
    simp only [second, he] at hh
    rwa [quadratic_second hd] at hh
  have hn := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hn
  exact (not_lt_of_ge hn) (add_pos_of_nonneg_of_pos hs (mul_pos hε (by positivity)))


private theorem barrier_negative {x z y : E} {k : ℝ} (hne : y ≠ x)
    (hd : dist x z ≤ dist y z) (hk : |k * ⟪x-z, y-x⟫| < 1) :
    barrier x (x - z) k y < 0 := by
  have hp : 0 < ‖y - x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  rw [dist_eq_norm, dist_eq_norm, show y - z = x - z + (y - x) by abel] at hd
  have h := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [norm_add_sq_real] at h
  unfold barrier
  rcases lt_or_ge ⟪x-z,y-x⟫ 0 with ha | ha
  · nlinarith [mul_nonneg (sub_nonneg.mpr (abs_lt.mp hk).1.le) (neg_nonneg.mpr ha.le)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (abs_lt.mp hk).2.le) ha]

variable [ProperSpace E]

omit [InnerProductSpace ℝ E] in
private theorem perturbed_maximum {f b : E → ℝ} {x : E} {r : ℝ} (hr : 0 < r)
    (hf : ∀ y ∈ closedBall x r, ContinuousAt f y)
    (hmax : ∀ y ∈ closedBall x r, f y ≤ f x)
    (hb : Continuous b) (hx : b x = 0)
    (hneg : ∀ y ∈ closedBall x r, y ≠ x → f y = f x → b y < 0) :
    ∃ ε > 0, ∃ y ∈ ball x r, IsLocalMax (fun t => f t + ε * b t) y := by
  let K := closedBall x r \ ball x r
  have hK : IsCompact K := (isCompact_closedBall x r).diff isOpen_ball
  have he : ∀ᶠ ε : ℝ in 𝓝 0, ∀ y ∈ K, f y + ε * b y < f x ∨ b y < 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    rcases (hmax y hy.1).lt_or_eq with hlt | heq
    · have hcont : ContinuousAt (fun p : ℝ × E => f p.2 + p.1 * b p.2) (0, y) :=
        ((hf y hy.1).comp continuousAt_snd).add
          (continuousAt_fst.mul (hb.continuousAt.comp continuousAt_snd))
      exact (hcont.eventually_lt (continuousAt_const (y := f x)) (by simpa)).mono
        (fun _ h => Or.inl h)
    · have h0 := hneg y hy.1 (fun h => hy.2 (h.symm ▸ mem_ball_self hr)) heq
      have hcont : ContinuousAt (fun p : ℝ × E => b p.2) (0, y) := hb.continuousAt.comp continuousAt_snd
      exact (hcont.eventually_lt (continuousAt_const (y := (0 : ℝ))) h0).mono
        (fun _ h => Or.inr h)
  obtain ⟨ε, hε, hε'⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds he)).exists
  change 0 < ε at hε
  refine ⟨ε, hε, (isCompact_closedBall x r).exists_isLocalMax_mem_open ball_subset_closedBall
    (fun y hy => ((hf y hy).add (continuousAt_const.mul hb.continuousAt)).continuousWithinAt)
    (mem_closedBall_self hr.le) ?_ isOpen_ball⟩
  intro y hy
  simp only [hx, mul_zero, add_zero]
  rcases hε' y hy with h | h
  · exact h
  · exact (add_lt_of_neg_right (f y) (mul_neg_of_pos_of_neg hε h)).trans_le (hmax y hy.1)


omit [ProperSpace E] in
private theorem positive_trace {v : E → ι → E} {w x : E}
    (hv : ∀ i, ContinuousAt (fun y => v y i) x)
    (hw : ∃ i, ⟪w, v x i⟫ ≠ 0) :
    ∃ k : ℝ, ∀ᶠ y in 𝓝 x, 0 < ∑ i, (k * ⟪w, v y i⟫ ^ 2 - 2 * ‖v y i‖ ^ 2) := by
  have hA : 0 < ∑ i, ⟪w, v x i⟫ ^ 2 := by
    obtain ⟨i, hi⟩ := hw
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  obtain ⟨k, hk⟩ := exists_gt ((∑ i, 2 * ‖v x i‖ ^ 2) / ∑ i, ⟪w, v x i⟫ ^ 2)
  have hc : ContinuousAt (fun y => ∑ i, (k * ⟪w, v y i⟫ ^ 2 - 2 * ‖v y i‖ ^ 2)) x := by
    apply tendsto_finsetSum
    intro i _
    exact ((continuousAt_const.mul ((continuousAt_const.inner (hv i)).pow 2)).sub
      (continuousAt_const.mul ((hv i).norm.pow 2))).tendsto
  refine ⟨k, continuousAt_const.eventually_lt hc ?_⟩
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_pos]
  exact (div_lt_iff₀ hA).mp hk

/-- Local strong maximum principle for elliptic traces. The directions
can vary continuously. No derivatives of these coefficients occur. -/
theorem strong_maximum {f : E → ℝ} {U : Set E} {v : E → ι → E}
    (ho : IsOpen U) (hc : ∀ y ∈ U, ContDiffAt ℝ 2 f y)
    (hv : ∀ y ∈ U, ∀ i, ContinuousAt (fun z => v z i) y)
    (span : ∀ y ∈ U, ∀ w : E, w ≠ 0 → ∃ i, ⟪w, v y i⟫ ≠ 0)
    (hs : ∀ y ∈ U, 0 ≤ ∑ i, second f y (v y i))
    {p : E} (hp : p ∈ U) (hM : ∀ y ∈ U, f y ≤ f p) :
    ∀ᶠ y in 𝓝 p, f y = f p := by
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp)
  have hsub : closedBall p R ⊆ U := hRU
  have hfc : ContinuousOn f (closedBall p R) :=
    fun y hy => (hc y (hsub hy)).continuousAt.continuousWithinAt
  let A := closedBall p R ∩ f ⁻¹' {f p}
  have hA : IsCompact A := (isCompact_closedBall p R).of_isClosed_subset
    (hfc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton) inter_subset_left
  have hpA : p ∈ A := ⟨mem_closedBall_self hR.le, rfl⟩
  filter_upwards [Metric.ball_mem_nhds p (half_pos hR)] with z hz
  by_contra hn
  obtain ⟨x, hx, hxz⟩ := hA.exists_isMinOn ⟨p, hpA⟩
      (show ContinuousOn (fun y => dist y z) A by fun_prop)
  have he : f x = f p := hx.2
  have hxp : dist x p < R := by
    have h1 : dist x z ≤ dist p z := hxz hpA
    rw [dist_comm p z] at h1
    have h2 : dist z p < R / 2 := hz
    linarith [dist_triangle x z p]
  have hxU := hsub hx.1
  have hw : x - z ≠ 0 := sub_ne_zero.mpr (fun eq => hn (eq ▸ he))
  obtain ⟨k, hk⟩ := positive_trace (hv x hxU) (span x hxU (x - z) hw)
  have hnear : ∀ᶠ y in 𝓝 x, |k * ⟪x-z, y-x⟫| < 1 := by
    have h : ContinuousAt (fun y => |k * ⟪x-z,y-x⟫|) x := by fun_prop
    exact h.eventually_lt continuousAt_const (by simp)
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((hk.and hnear).and (show ∀ᶠ y in 𝓝 x, y ∈ ball p R from isOpen_ball.mem_nhds hxp))
  have hrr : closedBall x r ⊆ closedBall p R :=
    fun y hy => ball_subset_closedBall (hrt hy).2
  obtain ⟨ε, hε, y, hy, hm⟩ := perturbed_maximum (f := f) (b := barrier x (x-z) k) hr
    (fun y hy => (hc y (hsub (hrr hy))).continuousAt)
    (fun y hy => (hM y (hsub (hrr hy))).trans_eq he.symm)
    (by unfold barrier; fun_prop) (by simp [barrier])
    (fun y hy hne he' => barrier_negative hne (hxz (show y ∈ A from ⟨hrr hy, he'.trans he⟩))
      (hrt hy).1.2)
  have hyU := hsub (hrr (ball_subset_closedBall hy))
  exact strict_barrier x (x-z) y (v y) k (hc y hyU) (hs y hyU)
    (hrt (ball_subset_closedBall hy)).1.1 hε hm

end
end NonlinearBKNMorphism.Vanishing
