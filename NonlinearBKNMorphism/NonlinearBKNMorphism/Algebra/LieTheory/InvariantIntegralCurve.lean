import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local integral curves for the left invariant fields used in the
connected-center argument preceding Definition 2.34 of Li–Sheng. -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ComplexFiberBundle.Algebra.LieGroups.RealCenter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma near {X : Type*} [TopologicalSpace X] {a : X} {P : X → Prop}
    (h : ∀ᶠ x in 𝓝 a, P x) : ∀ᶠ y in 𝓝 a, ∀ᶠ x in 𝓝 y, P x := by
  have ha : a ∈ interior {x | P x} := mem_interior_iff_mem_nhds.mpr h
  filter_upwards [isOpen_interior.mem_nhds ha] with y hy
  exact mem_interior_iff_mem_nhds.mp hy

lemma separate {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} {P : X × Y → Prop}
    (h : ∀ᶠ p in 𝓝 (x,y), P p) : ∀ᶠ a in 𝓝 x, ∀ᶠ b in 𝓝 y, P (a,b) := by
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp h
  filter_upwards [hs] with a ha
  filter_upwards [ht] with b hb
  exact hst (show (a,b) ∈ s ×ˢ t from ⟨ha,hb⟩)

lemma ray (v : E) : HasDerivAt (fun t : ℝ => t • v) v 0 := by
  simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v

lemma rayLimit (v : E) : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
  simpa only [zero_smul] using (ray v).continuousAt.tendsto

lemma along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {D : E →L[ℝ] F} {x v : E} {u : ℝ → E} {t : ℝ}
    (hf : HasFDerivAt f D x) (hu : HasDerivAt u v t) (h : u t = x) :
    HasDerivAt (fun s => f (u s)) (D v) t := by
  subst x
  exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (l := f) t hf hu

lemma shiftDeriv {f : ℝ → E} {a b : ℝ} {v : E} {u : ℝ → ℝ}
    (hf : HasDerivAt f v a) (hu : HasDerivAt u 1 b) (h : u b = a) :
    HasDerivAt (fun s => f (u s)) v b := by
  subst a
  simpa only [Function.comp_def, one_smul] using hf.scomp b hu

lemma constantBall [CompleteSpace E] {f : ℝ → E} {r : ℝ} (hr : 0 < r)
    (h : ∀ t ∈ Metric.ball (0 : ℝ) r, HasDerivAt f 0 t)
    {s : ℝ} (hs : s ∈ Metric.ball (0 : ℝ) r) : f s = f 0 := by
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs
  have hi : ∀ t ∈ uIcc (0 : ℝ) s, HasDerivAt f 0 t := by
    intro t ht
    apply h
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_lt_of_le (lt_min (neg_lt_zero.mpr hr) hs.1) ht.1,
      lt_of_le_of_lt ht.2 (max_lt hr hs.2)⟩
  have e : (∫ _ in (0 : ℝ)..s, (0 : E)) = f s - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hi intervalIntegrable_const
  exact sub_eq_zero.mp (by simpa using e.symm)

lemma constantNear [CompleteSpace E] {f : ℝ → E}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f 0 t) :
    ∀ᶠ t in 𝓝 (0 : ℝ), f t = f 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
  exact constantBall hr (fun _ hu => hs hu) ht

lemma constantNearPair [CompleteSpace E] {f : ℝ → ℝ → E}
    (h : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), HasDerivAt (f p.1) 0 p.2) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), f p.1 p.2 = f p.1 0 := by
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ht
  have h1 : Tendsto Prod.fst (𝓝 ((0,0) : ℝ × ℝ)) (𝓝 0) := continuous_fst.tendsto _
  have h2 : Tendsto Prod.snd (𝓝 ((0,0) : ℝ × ℝ)) (𝓝 0) := continuous_snd.tendsto _
  filter_upwards [h1 hs, h2 (Metric.ball_mem_nhds (0 : ℝ) hr)] with p hp hq
  exact constantBall hr (fun u hu => hst (show (p.1,u) ∈ s ×ˢ t from ⟨hp,hr' hu⟩)) hq

private def Good (r : ℝ) (u : ℝ → E) : Prop := Continuous u ∧ ∀ t, ‖u t‖ ≤ r

private lemma fixedCurve [CompleteSpace E] (r : ℝ) (hr : 0 < r)
    (T : (ℝ → E) → ℝ → E)
    (hm : ∀ u, Good r u → Good r (T u))
    (hc : ∀ u v, Good r u → Good r v → ∀ B : ℝ, 0 ≤ B →
      (∀ t, dist (u t) (v t) ≤ B) → ∀ t, dist (T u t) (T v t) ≤ B / 2) :
    ∃ u, Good r u ∧ T u = u := by
  let u : ℕ → ℝ → E := fun n => (T^[n]) (fun _ => 0)
  have step (n : ℕ) : u (n+1) = T (u n) := Function.iterate_succ_apply' T n _
  have good (n : ℕ) : Good r (u n) := by
    induction n with
    | zero =>
      change Good r (fun _ : ℝ => (0 : E))
      exact ⟨continuous_const, fun _ => by simpa using hr.le⟩
    | succ n ih => rw [step]; exact hm _ ih
  let B (n : ℕ) := (1/2 : ℝ)^n * (2*r)
  have bp (n : ℕ) : 0 ≤ B n := by unfold B; positivity
  have bs (n : ℕ) : B (n+1) = B n / 2 := by unfold B; rw [pow_succ]; ring
  have bl : Tendsto B atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)).mul_const (2*r)
  have small (ε : ℝ) (he : 0 < ε) : ∃ n, B n < ε := by
    have h : ∀ᶠ n in atTop, B n < ε := bl (Iio_mem_nhds he)
    exact h.exists
  have tail (n : ℕ) : ∀ m ≥ n, ∀ t, dist (u n t) (u m t) ≤ B n := by
    induction n with
    | zero =>
      intro m _ t
      rw [dist_eq_norm_sub]
      simp only [B, pow_zero, one_mul]
      linarith [norm_sub_le (u 0 t) (u m t), (good 0).2 t, (good m).2 t]
    | succ n ih =>
      intro m hmn t
      cases m with
      | zero => exact False.elim (Nat.not_succ_le_zero n hmn)
      | succ m =>
        rw [step n, step m, bs]
        exact hc _ _ (good n) (good m) _ (bp n) (ih m (Nat.le_of_succ_le_succ hmn)) t
  have cauchy (t : ℝ) : CauchySeq (fun n => u n t) := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨N,hN⟩ := small (ε/2) (by linarith)
    refine ⟨N,?_⟩
    intro m hm n hn
    have d := dist_triangle (u m t) (u N t) (u n t)
    rw [dist_comm (u m t) (u N t)] at d
    exact lt_of_le_of_lt d (by linarith [tail N m hm t,tail N n hn t])
  choose f hf using fun t => cauchySeq_tendsto_of_complete (cauchy t)
  have close (n : ℕ) (t : ℝ) : dist (u n t) (f t) ≤ B n := by
    exact le_of_tendsto (tendsto_const_nhds.dist (hf t))
      ((eventually_ge_atTop n).mono fun m hm => tail n m hm t)
  have cf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := small (ε/3) (by linarith)
    obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
      ((good n).1.continuousAt (x := x)) (ε/3) (by linarith)
    refine ⟨δ,hδ,?_⟩
    intro y hy
    have d := dist_triangle (f y) (u n y) (f x)
    rw [dist_comm (f y) (u n y)] at d
    linarith [dist_triangle (u n y) (u n x) (f x),close n y,close n x,@h y hy]
  have gf : Good r f := ⟨cf,fun t => le_of_tendsto (hf t).norm
    (Eventually.of_forall fun n => (good n).2 t)⟩
  refine ⟨f,gf,?_⟩
  funext t
  apply dist_eq_zero.mp
  by_contra hne
  obtain ⟨n,hn⟩ := small _ (lt_of_le_of_ne dist_nonneg (Ne.symm hne))
  have h := hc f (u n) gf (good n) _ (bp n)
    (fun s => by rw [dist_comm]; exact close n s) t
  rw [← step n] at h
  have h' := close (n+1) t
  rw [bs] at h'
  linarith [dist_triangle (T f t) (u (n+1) t) (f t)]

/-- A local integral curve through zero, with smoothness obtained by
successively differentiating its differential equation. -/
theorem integralCurve [CompleteSpace E] (F : E → E) (hf : ContDiffAt ℝ ∞ F 0) :
    ∃ u : ℝ → E, u 0 = 0 ∧ Continuous u ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (F (u t)) t) ∧ ContDiffAt ℝ ∞ u 0 := by
  have hf1 : ContDiffAt ℝ 1 F 0 := hf.of_le (by simp)
  obtain ⟨K,s,hs,hL⟩ := hf1.exists_lipschitzOnWith
  obtain ⟨ρ,hρ,hb⟩ := Metric.mem_nhds_iff.mp hs
  let r := ρ / 2
  have hr : 0 < r := by unfold r; linarith
  have mem (x : E) (hx : ‖x‖ ≤ r) : x ∈ s := by
    apply hb
    rw [Metric.mem_ball,dist_zero_right]
    unfold r at hx
    linarith
  have lip (x y : E) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
      dist (F x) (F y) ≤ (K : ℝ) * dist x y := by
    apply hL.dist_le_mul
    · exact mem x hx
    · exact mem y hy
  have k0 : 0 ≤ (K : ℝ) := K.coe_nonneg
  let A := (K : ℝ) * r + ‖F 0‖ + 1
  have hA : 0 < A := by unfold A; positivity
  have bound (x : E) (hx : ‖x‖ ≤ r) : ‖F x‖ ≤ A := by
    have h := lip x 0 hx (by simpa using hr.le)
    rw [dist_zero_right] at h
    have h' := dist_triangle (F x) (F 0) (0 : E)
    rw [dist_zero_right,dist_zero_right] at h'
    unfold A
    linarith [mul_le_mul_of_nonneg_left hx k0]
  let d := min (r/A) ((1/2 : ℝ)/((K : ℝ)+1))
  have hd : 0 < d := by unfold d; positivity
  have da : A*d ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp (min_le_left _ _)
  have dk : (K : ℝ)*d ≤ 1/2 := by
    have h : d * ((K : ℝ)+1) ≤ 1/2 :=
      (le_div_iff₀ (by positivity : 0 < (K : ℝ)+1)).mp (min_le_right _ _)
    linarith
  let c (t : ℝ) := max (-d) (min d t)
  have cb (t : ℝ) : |c t| ≤ d := by
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have ce : ∀ᶠ t in 𝓝 (0 : ℝ), c t = t := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hd) hd] with t ht
    simp only [c,min_eq_right ht.2.le,max_eq_right ht.1.le]
  have comp (u : ℝ → E) (hu : Good r u) : Continuous (fun t => F (u t)) :=
    hL.continuousOn.comp_continuous hu.1 (fun t => mem _ (hu.2 t))
  have deriv (u : ℝ → E) (hu : Good r u) (t : ℝ) :
      HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, F (u s)) (F (u t)) t := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (comp u hu).intervalIntegrable _ _
    · exact (comp u hu).stronglyMeasurableAtFilter volume (𝓝 t)
    · exact (comp u hu).continuousAt
  have estimate (f : ℝ → E) (B : ℝ) (hB : 0 ≤ B)
      (h : ∀ t, ‖f t‖ ≤ B) (t : ℝ) : ‖∫ s in (0 : ℝ)..c t, f s‖ ≤ B*d := by
    have hh : ‖∫ s in (0 : ℝ)..c t, f s‖ ≤ B * |c t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => h x)
    rw [sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (cb t) hB)
  let T : (ℝ → E) → ℝ → E := fun u t => ∫ s in (0 : ℝ)..c t, F (u s)
  have hm (u : ℝ → E) (hu : Good r u) : Good r (T u) := by
    have hi : Continuous (fun x => ∫ s in (0 : ℝ)..x, F (u s)) :=
      continuous_iff_continuousAt.mpr fun x => (deriv u hu x).continuousAt
    have cc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
    exact ⟨hi.comp cc,fun t => (estimate _ A hA.le
      (fun s => bound (u s) (hu.2 s)) t).trans da⟩
  have hc (u v : ℝ → E) (hu : Good r u) (hv : Good r v) (B : ℝ) (hB : 0 ≤ B)
      (h : ∀ t, dist (u t) (v t) ≤ B) (t : ℝ) : dist (T u t) (T v t) ≤ B / 2 := by
    rw [dist_eq_norm_sub]
    unfold T
    rw [← intervalIntegral.integral_sub ((comp u hu).intervalIntegrable _ _)
      ((comp v hv).intervalIntegrable _ _)]
    have hs' (x : ℝ) : ‖F (u x) - F (v x)‖ ≤ (K : ℝ)*B := by
      rw [← dist_eq_norm_sub]
      exact (lip _ _ (hu.2 x) (hv.2 x)).trans (mul_le_mul_of_nonneg_left (h x) k0)
    apply (estimate _ _ (mul_nonneg k0 hB) hs' t).trans
    linarith [mul_le_mul_of_nonneg_right dk hB]
  obtain ⟨u,hu,he⟩ := fixedCurve r hr T hm hc
  have eu : u =ᶠ[𝓝 0] (fun t => ∫ s in (0 : ℝ)..t, F (u s)) := by
    filter_upwards [ce] with t ht
    exact (congrFun he.symm t).trans (by simp only [T,ht])
  have u0 : u 0 = 0 := by rw [eu.eq_of_nhds]; simp
  have ode : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (F (u t)) t := by
    filter_upwards [near eu] with t ht
    exact (deriv u hu t).congr_of_eventuallyEq ht
  refine ⟨u,u0,hu.1,ode,?_⟩
  rw [contDiffAt_infty]
  intro n
  induction n with
  | zero =>
    simpa using (contDiff_zero.mpr hu.1 : ContDiff ℝ 0 u).contDiffAt (x := 0)
  | succ n ih =>
    have hf' : ContDiffAt ℝ n F (u 0) := by rw [u0]; exact hf.of_le (by simp)
    let J : E →L[ℝ] (ℝ →L[ℝ] E) :=
      ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)
    have hnext := (contDiffAt_succ_iff_hasFDerivAt
        (𝕜 := ℝ) (n := n) (f := u) (x := 0)).mpr
      ⟨fun t => J (F (u t)),
        ⟨{t | HasDerivAt u (F (u t)) t}, ode, fun t ht =>
          (show HasDerivAt u (F (u t)) t from ht).hasFDerivAt⟩,
        J.contDiff.contDiffAt.comp 0 (hf'.comp 0 ih)⟩
    simpa only [Nat.cast_succ] using hnext

end ComplexFiberBundle.Algebra.LieGroups.RealCenter
end
