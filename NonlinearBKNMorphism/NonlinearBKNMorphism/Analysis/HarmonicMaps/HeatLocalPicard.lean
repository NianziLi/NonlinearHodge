import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatPicardStep
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Set Filter Metric
open scoped Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- On the time strip a nonnegative exponential rate can only decrease
a uniform error. The coefficient of the high-order term is unchanged. -/
private theorem weight_estimate {a t K M C x y : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hm : Real.exp (-a * t) * x ≤ M) (h : y ≤ K * x + C) :
    Real.exp (-a * t) * y ≤ K * M + C := by
  have he : Real.exp (-a * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) ht)
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  rw [mul_add, mul_left_comm _ K x]
  exact add_le_add (mul_le_mul_of_nonneg_left hm hK) (mul_le_of_le_one_left hC he)

/-- A local nonlinear substitution is a Picard step when the dependence
on the highest jet is Lipschitz with a continuous bound. Uniform continuity
on compact sets handles all the lower jets simultaneously. -/
theorem localPicard {E W X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y]
    {T : ℝ} {c : E} {r : ℝ} {low : ℕ → ℝ × E → W}
    {u : ℕ → ℝ × E → X} {v : ℕ → ℝ × E → Y}
    (hb : WindowBounded T low) (hc : WindowCauchy T low)
    (R : E × W × X → Y) (hR : Continuous R)
    (L : E × W → ℝ) (hL : Continuous L)
    (hLip : ∀ x w y z, ‖R (x,w,y) - R (x,w,z)‖ ≤ L (x,w) * ‖y-z‖)
    (he : ∀ i p, v i p = R (p.2,low i p,u i p))
    (hs : ∀ i p, p.2 ∉ closedBall c r → v i p = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : ℝ, 0 ≤ a → PicardStep T a K u v := by
  obtain ⟨B,_,hB⟩ := hb
  have hlo (i : ℕ) (p : ℝ × E) (hp : p.1 ∈ Icc 0 T) : low i p ∈ closedBall (0 : W) B := by
    rw [mem_closedBall,dist_zero_right]
    simpa using hB i p hp
  have hcomp := (isCompact_closedBall c r).prod (isCompact_closedBall (0 : W) B)
  obtain ⟨k,hk⟩ := hcomp.exists_bound_of_continuousOn hL.continuousOn
  let K := max 0 k
  have hK : 0 ≤ K := le_max_left _ _
  have lip (i : ℕ) (p : ℝ × E) (hp : p.1 ∈ Icc 0 T) (hx : p.2 ∈ closedBall c r)
      (y z : X) : ‖R (p.2,low i p,y) - R (p.2,low i p,z)‖ ≤ K * ‖y-z‖ := by
    have hL' : L (p.2,low i p) ≤ K :=
      (le_abs_self _).trans ((hk _ ⟨hx,hlo i p hp⟩).trans (le_max_right _ _))
    exact (hLip _ _ _ _).trans (mul_le_mul_of_nonneg_right hL' (norm_nonneg _))
  refine ⟨K,hK,fun a ha => ⟨?_,?_⟩⟩
  · have hR₀ : Continuous (fun q : E × W => R (q.1,q.2,0)) :=
      hR.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    obtain ⟨C,hC⟩ := hcomp.exists_bound_of_continuousOn hR₀.continuousOn
    refine ⟨max 0 C,le_max_left _ _,?_⟩
    intro i M hM hm p hp
    by_cases hx : p.2 ∈ closedBall c r
    · refine weight_estimate ha hp.1 hK (le_max_left _ _) (hm p hp) ?_
      rw [he i p]
      have h := lip i p hp hx (u i p) 0
      rw [sub_zero] at h
      exact (norm_le_norm_sub_add _ _).trans
        (add_le_add h ((hC (p.2,low i p) ⟨hx,hlo i p hp⟩).trans (le_max_right _ _)))
    · rw [hs i p hx,norm_zero,mul_zero]
      exact add_nonneg (mul_nonneg hK hM) (le_max_left _ _)
  · rintro ⟨D,_,hD⟩ ε hε
    have hhi (i : ℕ) (p : ℝ × E) (hp : p.1 ∈ Icc 0 T) : u i p ∈ closedBall (0 : X) D := by
      rw [mem_closedBall,dist_zero_right]
      simpa using hD i p hp
    have hbox := (isCompact_closedBall c r).prod
      ((isCompact_closedBall (0 : W) B).prod (isCompact_closedBall (0 : X) D))
    obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
      (hbox.uniformContinuousOn_of_continuous hR.continuousOn) ε hε
    obtain ⟨N,hN⟩ := hc (δ/2) (half_pos hδ)
    refine ⟨N,?_⟩
    intro i j hi hj M hM hm p hp
    by_cases hx : p.2 ∈ closedBall c r
    · refine weight_estimate ha hp.1 hK hε.le (hm p hp) ?_
      have hlow : ‖low i p - low j p‖ ≤ δ/2 := by
        simpa using hN i j hi hj p hp
      have hdist : dist (p.2, low i p, u j p) (p.2, low j p, u j p) < δ := by
        rw [Prod.dist_eq,Prod.dist_eq,dist_self,dist_self,dist_eq_norm]
        exact max_lt hδ (max_lt (hlow.trans_lt (half_lt_self hδ)) hδ)
      have hh := hd _ ⟨hx,hlo i p hp,hhi j p hp⟩ _ ⟨hx,hlo j p hp,hhi j p hp⟩ hdist
      rw [dist_eq_norm] at hh
      rw [Pi.sub_apply, Pi.sub_apply, he i p, he j p]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (R (p.2,low i p,u j p)) _).trans
        (add_le_add (lip i p hp hx _ _) hh.le)
    · rw [Pi.sub_apply,hs i p hx,hs j p hx,sub_zero,norm_zero,mul_zero]
      exact add_nonneg (mul_nonneg hK hM) hε.le

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
