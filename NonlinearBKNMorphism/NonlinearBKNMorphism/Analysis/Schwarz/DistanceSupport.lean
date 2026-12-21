import NonlinearBKNMorphism.Analysis.Schwarz.OmoriYau
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The Omori–Yau principle from local support functions

Choose the center separately for each approximate minimum. A small
quadratic penalty then keeps the minimizing point inside a unit ball.
Only local upper supports for the squared distance along the coordinate
axes are used. Neither differentiability of distance at the cut locus
nor comparison for arbitrarily large radii is required.
-/

noncomputable section

open Filter Set Metric
open scoped Topology Manifold

namespace NonlinearBKNMorphism.Schwarz

variable {M E ι : Type*} [MetricSpace M] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [ChartedSpace E M] [Fintype ι]

/-- A different one-variable upper support is allowed on every real
axis. Only the sum of their second derivatives is bounded. -/
def DistanceTraceBound (B : M → Module.Basis ι ℂ E) (A : ℝ) : Prop :=
  ∀ p q : M, dist p q ≤ 1 → ∃ F : ι × Bool → ℝ → ℝ,
    (∀ i, F i 0 = dist p q ^ 2 ∧ ContDiffAt ℝ 2 (F i) 0 ∧
      ∀ᶠ t in 𝓝 0, dist p (axis B q i t) ^ 2 ≤ F i t) ∧
    ∑ i, deriv (deriv (F i)) 0 ≤ A

private theorem deriv_bound {u : ℝ → ℝ} {c : ℝ} (h : DifferentiableAt ℝ u 0)
    (hmin : ∀ᶠ t in 𝓝 (0:ℝ), u 0 ≤ u t + c * |t|) :
    |deriv u 0| ≤ c := by
  apply abs_le.mpr
  constructor
  · apply ge_of_tendsto h.hasDerivAt.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin,hmin.filter_mono nhdsWithin_le_nhds] with t ht hu
    have hp : 0 < t := ht
    rw [abs_of_pos hp] at hu
    rw [zero_add,smul_eq_mul,← div_eq_inv_mul,le_div_iff₀ hp]
    linarith
  · apply le_of_tendsto h.hasDerivAt.tendsto_slope_zero_left
    filter_upwards [self_mem_nhdsWithin,hmin.filter_mono nhdsWithin_le_nhds] with t ht hu
    have hp : t < 0 := ht
    rw [abs_of_neg hp] at hu
    rw [zero_add,smul_eq_mul,← div_eq_inv_mul,div_le_iff_of_neg hp]
    linarith

private theorem second_bound {u F : ℝ → ℝ} {a : ℝ}
    (hu : ContDiffAt ℝ 2 u 0) (hF : ContDiffAt ℝ 2 F 0)
    (h : IsLocalMin (fun t => u t + a * F t) 0) :
    0 ≤ deriv (deriv u) 0 + a * deriv (deriv F) 0 := by
  let v := fun t => u t + a * F t
  have h₁ : deriv v =ᶠ[𝓝 0] fun t => deriv u t + a * deriv F t := by
    filter_upwards [hu.eventually (by simp),hF.eventually (by simp)] with t ht hs
    exact (((ht.differentiableAt (by simp)).hasDerivAt).add
      ((hs.differentiableAt (by simp)).hasDerivAt.const_mul a)).deriv
  have du := (hu.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dF := (hF.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h₂ : deriv (deriv v) 0 = deriv (deriv u) 0 + a * deriv (deriv F) 0 :=
    h₁.deriv_eq.trans (du.hasDerivAt.add (dF.hasDerivAt.const_mul a)).deriv
  rw [← h₂]
  by_contra! hn
  have hc : ContinuousAt v 0 := hu.continuousAt.add (continuousAt_const.mul hF.continuousAt)
  have hm := isLocalMax_of_deriv_deriv_neg hn h.deriv_eq_zero hc
  have he : v =ᶠ[𝓝 0] fun _ => v 0 := by
    filter_upwards [h,hm] with t ht hs using le_antisymm hs ht
  have hz := he.deriv.deriv_eq
  simp at hz
  exact hn.ne hz

private theorem penalized_min [ProperSpace M] [Nonempty M]
    {f : M → ℝ} (hf : Continuous f) (hb : BddBelow (range f))
    {a : ℝ} (ha : 0 < a) :
    ∃ p q : M, dist p q ≤ 1 ∧ f q < sInf (range f) + a ∧
      ∀ y, f q + a * dist p q ^ 2 ≤ f y + a * dist p y ^ 2 := by
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := exists_lt_of_csInf_lt (range_nonempty f)
    (lt_add_of_pos_right (sInf (range f)) ha)
  let F := fun y => f y + a * dist p y ^ 2
  have hc : Continuous F := by unfold F; fun_prop
  have hpp : p ∈ closedBall p 1 := mem_closedBall_self zero_le_one
  obtain ⟨q,hq,hm⟩ := (isCompact_closedBall p 1).exists_isMinOn ⟨p,hpp⟩ hc.continuousOn
  have he : F q ≤ f p := (hm hpp).trans_eq (by simp [F])
  have hq' : f q ≤ F q := le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))
  refine ⟨p,q,(dist_comm _ _).le.trans (mem_closedBall.mp hq),(hq'.trans he).trans_lt hp,?_⟩
  intro y
  by_cases hy : y ∈ closedBall p 1
  · exact hm hy
  rw [mem_closedBall,dist_comm,not_le] at hy
  have h1 : 1 ≤ dist p y ^ 2 := by nlinarith
  exact he.trans (hp.le.trans (add_le_add (csInf_le hb (mem_range_self y))
    (le_mul_of_one_le_right ha.le h1)))

variable [IsManifold 𝓘(ℝ,E) 2 M]

private theorem penalized_bounds (B : M → Module.Basis ι ℂ E)
    (hs : ∀ q i, ∀ᶠ t in 𝓝 (0:ℝ), dist q (axis B q i t) ≤ 2 * |t|)
    {A : ℝ} (hb : DistanceTraceBound B A)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 f)
    {a : ℝ} (ha : 0 < a)
    {p q : M} (h : dist p q ≤ 1)
    (hm : ∀ y, f q + a * dist p q ^ 2 ≤ f y + a * dist p y ^ 2) :
    partialNorm B f q ≤ 4 * Real.sqrt (Fintype.card (ι × Bool)) * a ∧
      -(A * a) / 2 ≤ laplacian B f q := by
  constructor
  · have h₁ (i : ι × Bool) : |deriv (f ∘ axis B q i) 0| ≤ 8 * a := by
      apply deriv_bound ((chartLine_contDiff hf q _).differentiableAt (by simp))
      filter_upwards [hs q i, Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num)
        (show (0:ℝ) < 1 by norm_num)] with t ht ht'
      have hta : |t| ≤ 1 := abs_le.mpr ⟨ht'.1.le,ht'.2.le⟩
      have hd : dist p (axis B q i t) ≤ dist p q + 2 * |t| :=
        (dist_triangle _ q _).trans (add_le_add le_rfl ht)
      have hh : dist p (axis B q i t) ^ 2 ≤ dist p q ^ 2 + 8 * |t| := by
        have hu := pow_le_pow_left₀ dist_nonneg hd 2
        nlinarith [mul_le_mul_of_nonneg_right h (abs_nonneg t),
          mul_le_mul_of_nonneg_right hta (abs_nonneg t)]
      have hz : axis B q i 0 = q := chartLine_zero _ _
      change f (axis B q i 0) ≤ f (axis B q i t) + 8 * a * |t|
      rw [hz]
      linarith [hm (axis B q i t),mul_le_mul_of_nonneg_left hh ha.le]
    have h₂ : ∑ i, deriv (f ∘ axis B q i) 0 ^ 2 ≤
        (Fintype.card (ι × Bool) : ℝ) * (8 * a) ^ 2 := by
      calc
        _ ≤ ∑ _ : ι × Bool, (8 * a) ^ 2 := Finset.sum_le_sum fun i _ => by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h₁ i) 2
        _ = _ := by simp
    unfold partialNorm
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    linarith
  · obtain ⟨F,hF,hA⟩ := hb p q h
    have hi (i : ι × Bool) :
        0 ≤ deriv (deriv (f ∘ axis B q i)) 0 + a * deriv (deriv (F i)) 0 := by
      apply second_bound (chartLine_contDiff hf q _) (hF i).2.1
      filter_upwards [(hF i).2.2] with t ht
      have hz : axis B q i 0 = q := chartLine_zero _ _
      change f (axis B q i 0) + a * F i 0 ≤ f (axis B q i t) + a * F i t
      rw [hz,(hF i).1]
      exact (hm _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht ha.le))
    have hsum := Finset.sum_nonneg (s := Finset.univ) fun i _ => hi i
    rw [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
    unfold laplacian
    linarith [mul_le_mul_of_nonneg_left hA ha.le]

/-- A uniform trace bound for upper supports of squared distance out to
radius one suffices for the full Omori–Yau conclusion. -/
theorem omoriYau_of_distanceTrace [ProperSpace M] [Nonempty M]
    (B : M → Module.Basis ι ℂ E)
    (hs : ∀ q i, ∀ᶠ t in 𝓝 (0:ℝ), dist q (axis B q i t) ≤ 2 * |t|)
    {A : ℝ} (hb : DistanceTraceBound B A) : OmoriYau B := by
  intro f hf hbd
  let G := 4 * Real.sqrt (Fintype.card (ι × Bool))
  let D := 2 + G + |A|
  have hG : 0 ≤ G := by unfold G; positivity
  have hD : 0 < D := by unfold D; positivity
  have hex (δ : ℝ) (hδ : 0 < δ) : ∃ q,
      f q < sInf (range f) + δ ∧ partialNorm B f q < δ ∧ -δ < laplacian B f q := by
    let a := δ / D
    have ha : 0 < a := div_pos hδ hD
    have he : D * a = δ := by unfold a; field_simp
    obtain ⟨p,q,h,hq,hm⟩ := penalized_min hf.continuous hbd ha
    obtain ⟨hg,hl⟩ := penalized_bounds B hs hb hf ha h hm
    have h₁ : 1 < D := by unfold D; linarith [abs_nonneg A]
    have h₂ : G < D := by unfold D; linarith [abs_nonneg A]
    have h₃ : A/2 < D := by unfold D; linarith [abs_nonneg A,le_abs_self A]
    refine ⟨q,hq.trans ?_,hg.trans_lt ?_,lt_of_lt_of_le ?_ hl⟩
    · linarith [mul_lt_mul_of_pos_right h₁ ha]
    · exact (mul_lt_mul_of_pos_right h₂ ha).trans_eq he
    · linarith [mul_lt_mul_of_pos_right h₃ ha]
  let δ := fun n : ℕ => ((n : ℝ) + 1)⁻¹
  choose p hp hg hl using fun n : ℕ => hex (δ n) (by unfold δ; positivity)
  refine ⟨p,?_,hg,hl⟩
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [one_div,δ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hi : Tendsto (fun n => sInf (range f) + δ n) atTop (𝓝 (sInf (range f))) := by
    simpa using hδ.const_add (sInf (range f))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    (fun n => csInf_le hbd (mem_range_self (p n))) (fun n => (hp n).le)

end NonlinearBKNMorphism.Schwarz

