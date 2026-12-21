import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalIteration

/-! # Summable corrections of every fixed order -/

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

variable {n m : ℕ} {C P h a H : ℕ → ℝ} {D : ℝ} {U : Set (TotalModel n m)}
    {J : ℕ → Field n m} {u : ℕ → TotalModel n m → Coord m}
    {e : ℕ → OpenPartialHomeomorph (TotalModel n m) (TotalModel n m)}

def EventualCosts (C : ℕ → ℝ) (m : ℕ) (D : ℝ) (P h a H : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → ∀ᶠ i in atTop, ∀ M : ℝ, 1 ≤ M →
    P j * highCost C m 16 j (radius (i+1)) (innerRadius i) (outerRadius i)
      (h i) D (stepD C m D i (h i) (a i)) (M * H i) ≤ M * H (i+1)

theorem Iteration.correction (v : Iteration C D P h a H J u e) (i : ℕ)
    {x : TotalModel n m} (hx : ‖x‖ ≤ innerRadius i) :
    JetAt 2 (stepD C m D i (h i) (a i)) (u i) x := by
  have ha : 0 ≤ a i := by rw [v.schedule.low]; positivity
  exact (v.step i).gain 1 _ ha (v.ready i).low x hx

theorem Iteration.eventually_high (v : Iteration C D P h a H J u e)
    (hc : EventualCosts C m D P h a H) (j : ℕ) (hj : 0 < j) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ i in atTop, ∀ x ∈ closedBall (0:TotalModel n m) (radius i),
      JetAt (j+1) (M*H i) (coeff (J i)) x := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hc j hj)
  obtain ⟨U,_,hk,hJ⟩ := (v.ready N).localField
  have hs (x) (hx : x ∈ closedBall (0:TotalModel n m) (radius N)) :
      ContDiffAt ℝ ∞ (coeff (J N)) x := (hJ.coefficient (hk hx)).1
  obtain ⟨A,hA,b⟩ := FiberSmoothing.compact_jet (isCompact_closedBall _ _) hs (j+1)
  have hH (i) : 1 ≤ H i := by
    rw [v.schedule.high]
    have := v.schedule.pos i
    exact (one_le_div (by positivity)).mpr (pow_le_one₀ this.le (v.schedule.small i))
  refine ⟨A,hA,eventually_atTop.2 ⟨N,?_⟩⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro x hx
    exact JetAt.raise (b _ hx) (le_mul_of_one_le_right (by positivity) (hH _))
  | succ i hi ih =>
    intro x hx
    have h0 := mul_nonneg (zero_le_one.trans hA) (zero_le_one.trans (hH i))
    exact ((v.step i).bound j hj _ h0 ih x hx).raise (hN i hi A hA)

theorem Iteration.correction_high (v : Iteration C D P h a H J u e)
    (hc : EventualCosts C m D P h a H) (j : ℕ) (hj : 0 < j) :
    ∀ᶠ i in atTop, ∀ x ∈ closedBall (0:TotalModel n m) (1/2),
      JetAt (j+2) (1/h i ^ 7) (u i) x := by
  obtain ⟨M,hm,hevent⟩ := v.eventually_high hc j hj
  have low : ∀ᶠ i in atTop, M * h i ≤ 1 :=
    (v.schedule.sum.tendsto_atTop_zero.const_mul M).eventually (ge_mem_nhds (by simp : M * 0 < (1:ℝ)))
  filter_upwards [hevent,hc j hj,low] with i hi hstep ht x hx
  have hh := v.schedule.pos i
  have hm' : 0 ≤ M * H i := by rw [v.schedule.high]; positivity
  have hs := v.schedule.margin i
  obtain ⟨hs₀,hr,_,_,_⟩ := radius_bounds i
  rw [mem_closedBall,dist_zero_right] at hx
  have h₁ := (v.step i).gain (j+1) _ hm' hi x (hx.trans (hs₀.trans hr).le)
  let N := rate C (innerRadius i) (outerRadius i) m (j+2) * (smoothingCost (h i) D 16 * (M * H i))
  have hn : 0 ≤ N := (norm_nonneg _).trans (h₁ _ le_rfl)
  have q := hstep M hm
  have h₂ : N ≤ M * H (i+1) := by
    apply le_trans _ q
    refine le_trans ?_ (le_mul_of_one_le_left ?_ (v.cost j))
    all_goals
      unfold highCost interiorCost
      have hp := sub_pos.mpr hs
      have hx := pow_nonneg
        (div_nonneg (sq_nonneg (j:ℝ)) hp.le) j
      change 0 ≤ rate C (innerRadius i) (outerRadius i) m (j+2) *
        (smoothingCost (h i) D 16 * (M * H i)) at hn
      try unfold N
      linarith
  refine h₁.raise (h₂.trans ?_)
  rw [v.schedule.high,v.schedule.ratio,mul_pow,
    show Real.sqrt (h i)^4 = h i ^ 2 by
      rw [show (4:ℕ)=2*2 from rfl,pow_mul,Real.sq_sqrt hh.le]]
  field_simp
  exact ht


private theorem small_root {h : ℝ} {k : ℕ} (hh : 0 < h) (hh' : h ≤ 1)
    (hk : 0 < k) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t^k = h := by
  have hv : h ∈ Icc ((0:ℝ)^k) (1^k) := by
    rw [zero_pow hk.ne',one_pow]
    exact ⟨hh.le,hh'⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one
    (show ContinuousOn (fun z : ℝ => z^k) (Icc 0 1) by fun_prop) hv
  refine ⟨t,ht.1.lt_of_ne ?_,ht.2,he⟩
  intro ht₀
  change t^k = h at he
  rw [←ht₀,zero_pow hk.ne'] at he
  exact hh.ne he

theorem Iteration.correction_estimate (v : Iteration C D P h a H J u e)
    (hc : EventualCosts C m D P h a H) (l : ℕ) :
    ∀ᶠ i in atTop, ∀ x : TotalModel n m, ‖x‖ ≤ 3/8 → JetAt l (h i) (u i) x := by
  let k := (l+1)*11
  have hk : 0 < k := by unfold k; omega
  obtain ⟨A,hA,T⟩ := FiberSmoothing.fiberJetInterpolation (TotalModel n m)
  let B := 1+2^k*A
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hz := v.schedule.sum.tendsto_atTop_zero
  have hm : ∀ᶠ i in atTop, h i ≤ (1/8/(k:ℝ)^2)^(l+1) :=
    hz.eventually (ge_mem_nhds (by positivity))
  have hb : ∀ᶠ i in atTop, B^l * h i ≤ 1 :=
    (hz.const_mul _).eventually (ge_mem_nhds (by simp))
  filter_upwards [v.correction_high hc k hk,hm,hb] with i hi ht₀ hb₀ x hx
  have hh := v.schedule.pos i
  have hh' := v.schedule.small i
  obtain ⟨t,ht,ht',he⟩ := small_root hh hh' (Nat.succ_pos l)
  have rt : (k:ℝ)^2*t ≤ 1/8 := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    apply (pow_le_pow_iff_left₀ ht.le (by positivity) (Nat.succ_ne_zero l)).mp
    exact he.le.trans ht₀
  let K := closedBall (0:TotalModel n m) (1/2)
  have sub : closedBall x ((k:ℝ)^2*t) ⊆ K := by
    apply closedBall_subset_closedBall'
    rw [dist_zero_right]
    linarith
  have h₀ (y : TotalModel n m) (hy : y ∈ K) :
      ‖iteratedFDeriv ℝ 0 (u i) y‖ ≤ h i^4 := by
    rw [show K = closedBall (0:TotalModel n m) (1/2) from rfl,
      mem_closedBall,dist_zero_right] at hy
    obtain ⟨s,r,_,_,_⟩ := radius_bounds i
    exact ((v.correction i (hy.trans (s.trans r).le)) 0 (by decide)).trans (v.schedule.move i)
  have h₁ (y : TotalModel n m) (hy : y ∈ K) :
      ‖iteratedFDeriv ℝ (0+k) (u i) y‖ ≤ h i^4/t^k := by
    have eq : t^k = h i^11 := by unfold k; rw [pow_mul,he]
    rw [Nat.zero_add,eq,show h i ^ 11 = h i ^ 4 * h i ^ 7 by rw [← pow_add],
      show h i ^ 4 / (h i ^ 4 * h i ^ 7) = 1 / h i ^ 7 by field_simp]
    exact hi y hy k (by omega)
  intro j hj
  have b := T K univ (isCompact_closedBall _ _) isOpen_univ (subset_univ _) _
    (u i) (v.step i).smooth.contDiffOn 0 k t (h i^4) ht (by positivity)
    h₀ h₁ _ sub j (by unfold k; omega)
  rw [Nat.zero_add] at b
  refine b.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  have low : h i ≤ t^j := he.ge.trans (pow_le_pow_of_le_one ht.le ht' (by omega))
  have u₀ := (pow_le_pow_right₀ hB hj).trans (le_refl (B^l))
  have f₀ := (mul_le_mul_of_nonneg_right u₀ hh.le).trans hb₀
  change B^j * h i^4 ≤ h i * t^j
  calc
    _ = (B^j * h i) * h i^3 := by ring
    _ ≤ 1 * h i^2 := mul_le_mul f₀ (pow_le_pow_of_le_one hh.le hh' (by decide))
      (by positivity) zero_le_one
    _ ≤ _ := by rw [one_mul,sq]; exact mul_le_mul_of_nonneg_left low hh.le


end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
