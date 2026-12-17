import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The interior estimate used in the compactness argument for Li–Sheng,
Theorem 5.16. We prove a two-point maximum principle for a scalar coordinate
function. The quadratic majorant below avoids differentiating the norm at zero. -/

noncomputable section

open Filter Set Metric
open scoped Topology InnerProductSpace

set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Analysis.HarmonicMaps.LocalCompactness

private theorem second_nonpos {f D : ℝ → ℝ} {b : ℝ}
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (D t) t)
    (hdd : HasDerivAt D b 0) : b ≤ 0 := by
  have hzero : 0 ≤ D 0 := by
    have hlim : Tendsto (slope f 0) (𝓝[<] (0 : ℝ)) (𝓝 (D 0)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd.self_of_nhds).mono_left
        (nhdsWithin_mono _ (fun t ht => (show t < 0 from ht).ne))
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin, hm.filter_mono nhdsWithin_le_nhds] with t ht hf
    rw [slope_def_field, sub_zero]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hf) (show t < 0 from ht).le
  apply le_of_not_gt
  intro hb
  have hright : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → 0 < D t := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hdd).eventually (lt_mem_nhds hb)
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h] with t ht
    intro ht0
    have hh : 0 < (D t - D 0) / t := by
      simpa only [slope_def_field, sub_zero] using
        ht (show t ∈ ({0} : Set ℝ)ᶜ from ht0.ne')
    have hp := (lt_div_iff₀ ht0).mp hh
    linarith
  have hloc : {t : ℝ | f t ≤ f 0 ∧ HasDerivAt f (D t) t ∧ (0 < t → 0 < D t)} ∈
      𝓝 (0 : ℝ) := hm.and (hd.and hright)
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hloc
  have hi : Icc (0 : ℝ) (r / 2) ⊆ ball 0 r := by
    intro t ht
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt (half_lt_self hr)
  have hp := half_pos hr
  have hend : r / 2 ∈ Icc (0 : ℝ) (r / 2) := ⟨hp.le, le_rfl⟩
  have hc : ContinuousOn f (Icc 0 (r / 2)) :=
    fun t ht => (hs (hi ht)).2.1.continuousAt.continuousWithinAt
  obtain ⟨s, hmem, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_, hend⟩ hc
  -- A strictly positive derivative excludes a minimum at any positive point.
  have noMin (t : ℝ) (ht : t ∈ Icc 0 (r / 2)) (ht0 : 0 < t)
      (hsmall : f t ≤ f s) : False := by
    have hdt := (hs (hi ht)).2
    have hlim : Tendsto (slope f t) (𝓝[<] t) (𝓝 (D t)) :=
      (hasDerivAt_iff_tendsto_slope.mp hdt.1).mono_left
        (nhdsWithin_mono _ (fun x hx => (show x < t from hx).ne))
    have hnear : ∀ᶠ x in 𝓝 t, 0 < x := lt_mem_nhds ht0
    refine (not_le_of_gt (hdt.2 ht0)) (le_of_tendsto hlim ?_)
    filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with x hx hx'
    have hxt : x < t := hx
    have hxi : x ∈ Icc (0 : ℝ) (r / 2) := ⟨hx'.le, hxt.le.trans ht.2⟩
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hsmall.trans (hmin hxi)))
      (sub_nonpos.mpr hxt.le)
  rcases lt_or_eq_of_le hmem.1 with hpos | heq
  · exact noMin s hmem hpos le_rfl
  subst s
  exact noMin (r / 2) hend hp (hs (hi hend)).1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem line_deriv (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa using ((hasDerivAt_id' t).smul_const v).const_add x

private theorem line_chain {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : E → G} {D : E →L[ℝ] G} (x v : E) (t : ℝ)
    (hu : HasFDerivAt u D (x + t • v)) :
    HasDerivAt (fun s : ℝ => u (x + s • v)) (D v) t := by
  simpa only [Function.comp_def] using hu.comp_hasDerivAt t (line_deriv x v t)

theorem line_tendsto (x v : E) :
    Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
  simpa only [zero_smul, add_zero] using (line_deriv x v 0).continuousAt.tendsto

theorem directional_le {u : E → ℝ} {x : E} {k : ℝ}
    (hu : DifferentiableAt ℝ u x)
    (h : ∀ᶠ y in 𝓝 x, u y - u x ≤ k * ‖y - x‖) (v : E) :
    fderiv ℝ u x v ≤ k * ‖v‖ := by
  have h₀ : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hu.hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ => u (x + t • v)) (fderiv ℝ u x v) 0 :=
    line_chain x v 0 h₀
  have hl : Tendsto (slope (fun t : ℝ => u (x + t • v)) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ u x v)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono _ (fun t ht => (show 0 < t from ht).ne'))
  refine le_of_tendsto hl ?_
  have hh := (line_tendsto x v).eventually h
  filter_upwards [self_mem_nhdsWithin, hh.filter_mono nhdsWithin_le_nhds] with t ht hh'
  have ht' : 0 < t := ht
  rw [slope_def_field, sub_zero, zero_smul, add_zero, div_le_iff₀ ht']
  simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht',
    mul_comm, mul_assoc, mul_left_comm] using hh'

private theorem line_jet {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (v : E) :
    (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => u (x + s • v))
      (fderiv ℝ u (x + t • v) v) t) ∧
    HasDerivAt (fun t : ℝ => fderiv ℝ u (x + t • v) v)
      (fderiv ℝ (fderiv ℝ u) x v v) 0 := by
  constructor
  · filter_upwards [(line_tendsto x v).eventually (hu.eventually (by simp))] with t ht
    exact line_chain x v t (ht.differentiableAt (by norm_num)).hasFDerivAt
  let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : HasFDerivAt (fun y => fderiv ℝ u y v)
      (L.comp (fderiv ℝ (fderiv ℝ u) x)) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact L.hasFDerivAt.comp x hd.hasFDerivAt
  exact line_chain x v 0 he

private theorem line_norm_sq (d h : E) (t : ℝ) :
    ‖d + t • h‖ ^ 2 = ‖d‖ ^ 2 + 2 * t * ⟪d, h⟫_ℝ + t ^ 2 * ‖h‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

private theorem norm_majorant (d h : E) (k c t : ℝ)
    (hd : 0 < ‖d‖) (hk : 0 ≤ k) (ht : 1 ≤ 2 * (1 + t * c)) :
    k * ‖d + t • h‖ ≤ k * ‖d‖ + k / ‖d‖ * ⟪d, h⟫_ℝ * t +
      k / ‖d‖ * ‖h - c • d‖ ^ 2 * (t * t) := by
  have hq : 2 * (1 + t * c) *
      (‖d‖ * ‖d + t • h‖ - ‖d‖ ^ 2 - t * ⟪d, h⟫_ℝ) ≤
      t ^ 2 * ‖h - c • d‖ ^ 2 := by
    have hsq := sq_nonneg (‖d + t • h‖ - (1 + t * c) * ‖d‖)
    rw [sub_sq, line_norm_sq] at hsq
    rw [norm_sub_rev h (c • d), norm_sub_sq_real, real_inner_smul_left,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linarith only [hsq]
  have hq' : ‖d‖ * ‖d + t • h‖ - ‖d‖ ^ 2 - t * ⟪d, h⟫_ℝ ≤
      t ^ 2 * ‖h - c • d‖ ^ 2 := by
    by_cases hp : 0 ≤ ‖d‖ * ‖d + t • h‖ - ‖d‖ ^ 2 - t * ⟪d, h⟫_ℝ
    · exact (le_mul_of_one_le_left hp ht).trans hq
    exact (le_of_not_ge hp).trans (by positivity)
  calc
    _ = k / ‖d‖ * (‖d‖ * ‖d + t • h‖) := by field_simp <;> ring
    _ ≤ k / ‖d‖ * (‖d‖ ^ 2 + t * ⟪d, h⟫_ℝ + t ^ 2 * ‖h - c • d‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hq']) (div_nonneg hk hd.le)
    _ = _ := by field_simp <;> ring

def score (u : E → ℝ) (z : E) (k C : ℝ) (p : E × E) : ℝ :=
  u p.1 - u p.2 - k * ‖p.1 - p.2‖ + C * ‖p.1 - p.2‖ ^ 2 - ‖p.2 - z‖ ^ 2

/-- Second variation at an off-diagonal maximum. The free scalar c removes
an arbitrary radial component of the relative velocity. -/
theorem hessian_comparison {u : E → ℝ} {x y z a b : E} {k C : ℝ}
    (hx : ContDiffAt ℝ 2 u x) (hy : ContDiffAt ℝ 2 u y)
    (hd : 0 < ‖x - y‖) (hk : 0 ≤ k) (c : ℝ)
    (hp : ∀ᶠ t in 𝓝 (0 : ℝ), score u z k C (x + t • a, y + t • b) ≤
      score u z k C (x, y)) :
    fderiv ℝ (fderiv ℝ u) x a a - fderiv ℝ (fderiv ℝ u) y b b ≤
      2 * (k / ‖x - y‖ * ‖a - b - c • (x - y)‖ ^ 2 - C * ‖a - b‖ ^ 2 + ‖b‖ ^ 2) := by
  let l := k / ‖x - y‖ * ⟪x - y, a - b⟫_ℝ - 2 * C * ⟪x - y, a - b⟫_ℝ +
    2 * ⟪y - z, b⟫_ℝ
  let m := k / ‖x - y‖ * ‖a - b - c • (x - y)‖ ^ 2 - C * ‖a - b‖ ^ 2 + ‖b‖ ^ 2
  let f (t : ℝ) := u (x + t • a) - u (y + t • b) - l * t - m * (t * t)
  let D (t : ℝ) := fderiv ℝ u (x + t • a) a - fderiv ℝ u (y + t • b) b -
    l * 1 - m * (1 * t + t * 1)
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), 1 ≤ 2 * (1 + t * c) := by
    have hc : ContinuousAt (fun t : ℝ => 2 * (1 + t * c)) 0 :=
      continuousAt_const.mul (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
    have hh : (1 : ℝ) < 2 * (1 + 0 * c) := by norm_num
    exact (hc.tendsto.eventually (lt_mem_nhds hh)).mono (fun _ h => h.le)
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0 := by
    filter_upwards [hp, hn] with t ht ht'
    have hr := norm_majorant (x - y) (a - b) k c t hd hk ht'
    dsimp only [score] at ht
    rw [show x + t • a - (y + t • b) = x - y + t • (a - b) by
      rw [smul_sub]; abel,
      show y + t • b - z = y - z + t • b by abel,
      line_norm_sq, line_norm_sq] at ht
    simp only [f, l, m, zero_smul, add_zero, mul_zero, sub_zero]
    linarith only [ht, hr]
  obtain ⟨hdx, hdx'⟩ := line_jet hx a
  obtain ⟨hdy, hdy'⟩ := line_jet hy b
  have hD : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (D t) t := by
    filter_upwards [hdx, hdy] with t hx' hy'
    exact (((hx'.sub hy').sub ((hasDerivAt_id' t).const_mul l)).sub
      (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul m))
  have hD' := (((hdx'.sub hdy').sub (hasDerivAt_const (0 : ℝ) (l * 1))).sub
    ((((hasDerivAt_id' (0 : ℝ)).const_mul 1).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const 1)).const_mul m))
  have h := second_nonpos hm hD hD'
  change _ ≤ 2 * m
  linarith only [h]

end ComplexFiberBundle.Analysis.HarmonicMaps.LocalCompactness

end
