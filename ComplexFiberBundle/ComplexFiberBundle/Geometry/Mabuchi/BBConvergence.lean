import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ComplexFiberBundle.Geometry.Mabuchi.Delta

set_option maxHeartbeats 2400000

variable {X : Type*} [MeasurableSpace X]

private theorem bounded_limit (μ : Measure X) [IsFiniteMeasure μ]
    {F : ℕ → X → ℝ} {u : X → ℝ} {M : ℝ}
    (hs : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) μ ∧ ∀ᵐ x ∂μ, ‖F n x‖ ≤ M)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (u x))) :
    (AEStronglyMeasurable u μ ∧ ∀ᵐ x ∂μ, ‖u x‖ ≤ M) ∧
      Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  let k := fun n : ℕ => max n N
  have hk : Tendsto k atTop atTop :=
    tendsto_atTop.2 fun a => (eventually_ge_atTop a).mono fun n hn =>
      hn.trans (le_max_left _ _)
  have hm (n : ℕ) := hN (k n) (le_max_right _ _)
  refine ⟨⟨?_,?_⟩,tendsto_integral_filter_of_dominated_convergence
    (fun _ => M) (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2)
    (integrable_const _) ht⟩
  · exact aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hm n).1)
      (ht.mono fun _ hx => hx.comp hk)
  · filter_upwards [ht,ae_all_iff.mpr (fun n => (hm n).2)] with x hx hm'
    exact le_of_tendsto (hx.comp hk).norm (Eventually.of_forall hm')

/-- Moving targets converging in three successive limits. Only the original
functions must be measurable. The intermediate limits can depend on the point. -/
theorem entropy_convergence (μ : Measure X) [IsFiniteMeasure μ]
    (f : ℕ → X → ℝ) (g : ℕ → ℕ → ℕ → X → ℝ)
    (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hg : ∀ R N j, AEStronglyMeasurable (g R N j) μ)
    (M : ℝ) (_hm : 0 ≤ M)
    (hfM : ∀ᵐ x ∂μ, ∀ j, |f j x| ≤ M)
    (hgM : ∀ᶠ R in atTop, ∀ᶠ N in atTop, ∀ᶠ j in atTop, ∀ᵐ x ∂μ, |g R N j x| ≤ M)
    (ht : ∀ᵐ x ∂μ, ∃ (u : ℝ) (h : ℕ → ℝ) (b : ℕ → ℕ → ℝ),
      Tendsto (fun j => f j x) atTop (𝓝 u) ∧ Tendsto h atTop (𝓝 u) ∧
      (∀ R, 1 ≤ R → Tendsto (b R) atTop (𝓝 (h R))) ∧
      (∀ R, 1 ≤ R → ∀ N, 1 ≤ N →
        Tendsto (fun j => g R N j x) atTop (𝓝 (b R N)))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ N in atTop, ∀ᶠ j in atTop,
      (∫ x, |f j x - g R N j x| ∂μ) ≤ ε := by
  let F := fun R N j x => |f j x - g R N j x|
  let B := fun R N x => limUnder atTop (fun j => F R N j x)
  let H := fun R x => limUnder atTop (fun N => B R N x)
  have hl : ∀ᵐ x ∂μ, Tendsto (fun R => H R x) atTop (𝓝 0) ∧
      ∀ R, 1 ≤ R → Tendsto (fun N => B R N x) atTop (𝓝 (H R x)) ∧
        ∀ N, 1 ≤ N → Tendsto (fun j => F R N j x) atTop (𝓝 (B R N x)) := by
    filter_upwards [ht] with x hx
    obtain ⟨u,h,b,hf',hh,hb,hg'⟩ := hx
    have hF (R) (hR : 1 ≤ R) (N) (hN : 1 ≤ N) :
        Tendsto (fun j => F R N j x) atTop (𝓝 |u - b R N|) :=
      (hf'.sub (hg' R hR N hN)).abs
    have hB (R) (hR : 1 ≤ R) : Tendsto (fun N => B R N x) atTop (𝓝 |u - h R|) := by
      apply ((tendsto_const_nhds (x := u)).sub (hb R hR)).abs.congr'
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (hF R hR N hN).limUnder_eq.symm
    constructor
    · have hh' : Tendsto (fun R => |u - h R|) atTop (𝓝 0) := by
        simpa only [sub_self,abs_zero] using ((tendsto_const_nhds (x := u)).sub hh).abs
      apply hh'.congr'
      filter_upwards [eventually_ge_atTop 1] with R hR
      exact (hB R hR).limUnder_eq.symm
    · intro R hR
      refine ⟨?_,fun N hN => ?_⟩
      · rw [show H R x = _ from (hB R hR).limUnder_eq]
        exact hB R hR
      · rw [show B R N x = _ from (hF R hR N hN).limUnder_eq]
        exact hF R hR N hN
  let good := fun (u : X → ℝ) => AEStronglyMeasurable u μ ∧ ∀ᵐ x ∂μ, ‖u x‖ ≤ 2 * M
  let I := fun (u : X → ℝ) => ∫ x, u x ∂μ
  have hj : ∀ᶠ R in atTop, ∀ᶠ N in atTop, good (B R N) ∧
      Tendsto (fun j => I (F R N j)) atTop (𝓝 (I (B R N))) := by
    filter_upwards [hgM,eventually_ge_atTop 1] with R hR hr
    filter_upwards [hR,eventually_ge_atTop 1] with N hN hn
    refine bounded_limit μ (F := F R N) (u := B R N) (M := 2*M) ?_
      (hl.mono fun _ h => (h.2 R hr).2 N hn)
    filter_upwards [hN] with j hj'
    refine ⟨((hf j).sub (hg R N j)).norm,?_⟩
    filter_upwards [hfM,hj'] with x hx hy
    simp only [F,Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans ((add_le_add (hx j) hy).trans_eq (two_mul M).symm)
  have hn : ∀ᶠ R in atTop, good (H R) ∧
      Tendsto (fun N => I (B R N)) atTop (𝓝 (I (H R))) := by
    filter_upwards [hj,eventually_ge_atTop 1] with R hR hr
    exact bounded_limit μ (hR.mono fun _ h => h.1) (hl.mono fun _ h => (h.2 R hr).1)
  have hr : Tendsto (fun R => I (H R)) atTop (𝓝 0) := by
    have h := (bounded_limit μ (u := fun _ => (0:ℝ)) (hn.mono fun _ h => h.1)
      (hl.mono fun _ h => h.1)).2
    simpa only [I,integral_zero] using h
  intro ε hε
  filter_upwards [hr.eventually (gt_mem_nhds hε),hn,hj] with R hR hN hj'
  filter_upwards [hN.2.eventually (gt_mem_nhds hR),hj'] with N hN' hj''
  filter_upwards [hj''.2.eventually (gt_mem_nhds hN')] with j hj'''
  exact hj'''.le

end ComplexFiberBundle.Geometry.Mabuchi.Delta
end
