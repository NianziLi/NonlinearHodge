import ComplexFiberBundle.Algebra.LieGroups.CartanProductDifferentialRank
import ComplexFiberBundle.Algebra.LieGroups.BoundedConjugationFixesRayClass
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Module
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter
open scoped Topology
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open NzLean.NonlinearHarmonicMetrics.BoundedConjugationFixesRayClass
open private ExpChart.diffAd ExpChart.Ad_one ExpChart.flow_deriv ExpChart.ad_smul
  from ComplexFiberBundle.Algebra.LieGroups.CartanAdjointWeightFlow
open private logOne oneTarget expMinus expNat expContinuous expPath chartVelocity reciprocal
  from ComplexFiberBundle.Algebra.LieGroups.CartanProductDifferentialRank
open private bracketSelf bracketAdd from ComplexFiberBundle.Algebra.LieGroups.BoundedConjugationFixesRayClass

namespace ComplexFiberBundle.Algebra.LieGroups.IntegralDirection

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  (c : ExpChart G E)

/- A one-parameter group is determined by its velocity in the chart. -/
private theorem evalVelocity (f : ℝ → G) (h₀ : f 0 = 1) (hc : ContinuousAt f 0)
    (hf : ∀ s t, f (s+t) = f s * f t) (v : E)
    (hd : HasDerivAt (fun t : ℝ => c.exp.symm (f t)) v 0) :
    c.exp v = f 1 := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨reciprocal, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have hv : Tendsto (fun n : ℕ => (n : ℝ) • c.exp.symm (f (n : ℝ)⁻¹)) atTop (𝓝 v) := by
    simpa only [Function.comp_def, zero_add, add_zero, h₀,logOne,sub_zero,inv_inv] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hn
  have hp (t : ℝ) (n : ℕ) : f (n * t) = (f t)^n := by
    induction n with
    | zero => simp [h₀]
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,hf,ih,pow_succ]
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ c.exp.target := by
    apply hc.tendsto.eventually
    apply c.exp.open_target.mem_nhds
    rw [h₀]
    exact oneTarget c
  refine tendsto_nhds_unique (((expContinuous c).tendsto v).comp hv) ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [reciprocal.eventually hm,eventually_gt_atTop (0 : ℕ)] with n hn' hi
  change f 1 = c.exp ((n : ℝ) • c.exp.symm (f (n : ℝ)⁻¹))
  rw [expNat,c.exp.right_inv hn',← hp,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hi.ne')]

theorem exp_conjugate (g : G) (X : E) :
    c.exp (c.Ad g X) = g * c.exp X * g⁻¹ := by
  let f := fun t : ℝ => g * c.exp (t • X) * g⁻¹
  have h : c.exp (c.Ad g X) = f 1 := by
    refine evalVelocity c f (by simp [f,c.exp_zero])
      ((continuousAt_const.mul (expPath c X).continuousAt).mul continuousAt_const) ?_ _ ?_
    · intro s t
      simp only [f,c.exp_add,mul_assoc,inv_mul_cancel_left]
    · simpa only [f,chartProduct, smul_zero, c.exp_zero, mul_one, add_zero] using
        chartVelocity c g X 0
  simpa only [f,one_smul] using h

theorem exp_add_commuting (X Y : E) (h : c.ad X Y = 0) :
    c.exp (X+Y) = c.exp X * c.exp Y := by
  have ha (t : ℝ) : c.Ad (c.exp (t • X)) Y = Y := by
    have d (s : ℝ) : HasDerivAt (fun r : ℝ => c.Ad (c.exp (r • X)) Y) 0 s := by
      simpa only [h,map_zero] using ExpChart.flow_deriv c X Y s
    have e := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
      (fun s => (d s).deriv) t 0
    simpa only [zero_smul,c.exp_zero,ExpChart.Ad_one] using e
  have hm (s t : ℝ) : c.exp (t • X) * c.exp (s • Y) = c.exp (s • Y) * c.exp (t • X) := by
    have e := exp_conjugate c (c.exp (t • X)) (s • Y)
    have m := ((c.Ad (c.exp (t • X))).restrictScalars ℝ).map_smul s Y
    change c.Ad (c.exp (t • X)) (s • Y) = s • c.Ad (c.exp (t • X)) Y at m
    rw [m,ha] at e
    exact mul_inv_eq_iff_eq_mul.mp e.symm
  let f := fun t : ℝ => c.exp (t • X) * c.exp (t • Y)
  have h : c.exp (X+Y) = f 1 := by
    refine evalVelocity c f (by simp [f,c.exp_zero])
      ((expPath c X).mul (expPath c Y)).continuousAt ?_ _ ?_
    · intro s t
      simp only [f,c.exp_add,mul_assoc]
      rw [← mul_assoc (c.exp (t • X)),hm,mul_assoc]
    · simpa only [f,chartProduct, one_mul, inv_one, mul_one, ExpChart.Ad_one] using
        chartVelocity c 1 X Y
  simpa only [f,one_smul] using h

private def twist (X : E) (z : ℂ) (t : ℝ) : E →L[ℂ] E :=
  Complex.exp (-(t:ℂ)*z) • c.Ad (c.exp (t • X))

omit [T2Space G] [FiniteDimensional ℂ E] in
private theorem twist_deriv (X v : E) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => twist c X z s v)
      (twist c X z t (c.ad X v - z • v)) t := by
  have d := ((((hasDerivAt_id' t).ofReal_comp).neg.mul_const z).cexp).smul
    (ExpChart.flow_deriv c X v t)
  simpa only [twist,smul_apply,Pi.smul_apply,Pi.neg_apply,smul_add,smul_neg,Complex.ofReal_one,
    neg_mul,one_mul,mul_neg,map_sub,map_smul,smul_sub,neg_smul,smul_smul,sub_eq_add_neg,map_add,map_neg,mul_comm z] using! d

omit [T2Space G] [FiniteDimensional ℂ E] in
theorem action_eigen (X v : E) (z : ℂ) (h : c.ad X v = z • v) :
    c.Ad (c.exp X) v = Complex.exp z • v := by
  have d (t : ℝ) : HasDerivAt (fun s : ℝ => twist c X z s v) 0 t := by
    simpa only [h,sub_self,map_zero] using twist_deriv c X v z t
  have eq := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) 1 0
  have e := congrArg (fun w : E => Complex.exp z • w) eq
  simpa only [twist,smul_apply,Complex.ofReal_one,Complex.ofReal_zero,
    zero_smul,one_smul,neg_mul,one_mul,neg_zero,zero_mul,c.exp_zero,ExpChart.Ad_one,
    Complex.exp_zero,smul_smul,← Complex.exp_add,add_neg_cancel,add_zero] using e

/- On a sufficiently short segment the entire twisted flow is close
to the identity, uniformly in time. -/
omit [T2Space G] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] in
private theorem small_twist :
    ∀ᶠ p : E × ℂ in 𝓝 ((0:E),(1:ℂ)), ∀ t ∈ Icc (0:ℝ) 1,
      ‖twist c p.1 (Complex.log p.2) t - ContinuousLinearMap.id ℂ E‖ ≤ 1 / 2 := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t _
  let p : (E × ℂ) × ℝ := ((0,1),t)
  have hs : ContinuousAt (fun w : (E × ℂ) × ℝ => w.2 • w.1.1) p := by fun_prop
  have ha : ContinuousAt (fun w : (E × ℂ) × ℝ => c.Ad (c.exp (w.2 • w.1.1))) p := by
    have h := (ExpChart.diffAd c).continuousAt
    exact ContinuousAt.comp (by simpa only [p,smul_zero] using h) hs
  have hl : ContinuousAt (fun w : (E × ℂ) × ℝ => Complex.log w.1.2) p :=
    ContinuousAt.comp (f := fun w : (E × ℂ) × ℝ => w.1.2) (g := Complex.log)
      (by exact continuousAt_clog Complex.one_mem_slitPlane) (continuousAt_fst.snd)
  have ht : ContinuousAt (fun w : (E × ℂ) × ℝ =>
      twist c w.1.1 (Complex.log w.1.2) w.2) p := by
    unfold twist
    exact ((continuousAt_snd.ofReal.neg.mul hl).cexp).smul ha
  have h0 : twist c p.1.1 (Complex.log p.1.2) p.2 = ContinuousLinearMap.id ℂ E := by
    ext v
    simp only [twist,p,Complex.log_one,smul_zero,mul_zero,Complex.exp_zero,one_smul,
      c.exp_zero,ExpChart.Ad_one,ContinuousLinearMap.id_apply]
  have hn := (ht.sub (continuousAt_const (y := ContinuousLinearMap.id ℂ E))).norm
  refine hn.tendsto.eventually (p := fun r : ℝ => r ≤ 1/2) ?_
  apply ge_mem_nhds
  simp only [Pi.sub_apply,h0,sub_self,norm_zero]
  norm_num

omit [T2Space G] [FiniteDimensional ℂ E] in
private theorem short_eigen (u : E) (q : ℂ) (hq : q ≠ 0) (v : E)
    (hv : c.Ad (c.exp u) v = q • v)
    (ht : ∀ t ∈ Icc (0:ℝ) 1,
      ‖twist c u (Complex.log q) t - ContinuousLinearMap.id ℂ E‖ ≤ 1 / 2) :
    c.ad u v = Complex.log q • v := by
  let F := twist c u (Complex.log q)
  let b := c.ad u v - Complex.log q • v
  have d (t : ℝ) : HasDerivAt (fun s : ℝ => F s v - s • b) (F t b - b) t := by
    simpa only [one_smul,F,b] using!
      (twist_deriv c u v (Complex.log q) t).sub ((hasDerivAt_id' t).smul_const b)
  have h : ‖(F 1 v - (1:ℝ) • b) - (F 0 v - (0:ℝ) • b)‖ ≤ (1/2:ℝ) * ‖b‖ := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ => (d t).hasDerivWithinAt) ?_
    intro t h
    exact (F t - ContinuousLinearMap.id ℂ E).le_of_opNorm_le (ht t ⟨h.1,h.2.le⟩) b
  have h0 : F 0 v = v := by
    simp only [F,twist,Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,
      zero_smul,one_smul,c.exp_zero,ExpChart.Ad_one]
  have h1 : F 1 v = v := by
    simp only [F,twist,smul_apply,Complex.ofReal_one,neg_mul,one_mul,Complex.exp_neg,
      Complex.exp_log hq,one_smul,hv,smul_smul,inv_mul_cancel₀ hq]
  rw [h0,h1,one_smul,zero_smul,sub_zero,sub_right_comm,sub_self,zero_sub,norm_neg] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg b] : ‖b‖ = 0))

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] in
private lemma eigen_bound (T : E →L[ℂ] E) (v : E) (q : ℂ) (hv : v ≠ 0)
    (h : T v = q • v) : dist q 1 ≤ dist T (ContinuousLinearMap.id ℂ E) := by
  rw [dist_eq_norm,dist_eq_norm]
  have h₁ := (T - ContinuousLinearMap.id ℂ E).le_opNorm v
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have he : (T - ContinuousLinearMap.id ℂ E) v = (q-1) • v := by
    change T v - v = _
    rw [h,sub_smul,one_smul]
  rw [he,norm_smul] at h₁
  exact le_of_mul_le_mul_right h₁ hp

omit [T2Space G] [FiniteDimensional ℂ E] [IsScalarTower ℝ ℂ E] in
private lemma approach_id :
    Tendsto (fun u : E => c.Ad (c.exp u)) (𝓝 0) (𝓝 (ContinuousLinearMap.id ℂ E)) := by
  have he : c.Ad (c.exp 0) = ContinuousLinearMap.id ℂ E := by
    apply ContinuousLinearMap.ext
    intro v
    rw [c.exp_zero,ExpChart.Ad_one]
    rfl
  have hh := (ExpChart.diffAd c).continuousAt.tendsto
  rw [he] at hh
  exact hh

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] in
private lemma eigen_eventually (T : E → E →L[ℂ] E)
    (hT : Tendsto T (𝓝 0) (𝓝 (ContinuousLinearMap.id ℂ E)))
    (P : E → ℂ → Prop) (hP : ∀ᶠ p : E × ℂ in 𝓝 ((0:E),(1:ℂ)), P p.1 p.2) :
    ∀ᶠ u in 𝓝 (0:E), ∀ q : ℂ, ∀ v : E, v ≠ 0 → T u v = q • v → P u q := by
  rw [nhds_prod_eq] at hP
  obtain ⟨U,hU,V,hV,h⟩ := Filter.mem_prod_iff.mp hP
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hV
  have hd : ∀ᶠ u in 𝓝 (0:E), dist (T u) (ContinuousLinearMap.id ℂ E) < ε :=
    Metric.tendsto_nhds.mp hT ε hε
  filter_upwards [hU,hd] with u hu hh
  intro q v hv hq
  have hδ : dist q 1 < ε := lt_of_le_of_lt (eigen_bound (T u) v q hv hq) hh
  have h₁ : q ∈ V := hb (Metric.mem_ball.mpr hδ)
  exact h (show (u,q) ∈ U ×ˢ V from ⟨hu,h₁⟩)

omit [T2Space G] [FiniteDimensional ℂ E] in
/-- Near zero the infinitesimal weight is the principal logarithm of
the multiplicative weight. This applies to all eigenvectors at once. -/
theorem local_log :
    ∀ᶠ u in 𝓝 (0:E), ∀ q : ℂ, q ≠ 0 → ∀ v : E,
      c.Ad (c.exp u) v = q • v → c.ad u v = Complex.log q • v := by
  let P (u : E) (q : ℂ) := ∀ t ∈ Icc (0:ℝ) 1,
      ‖twist c u (Complex.log q) t - ContinuousLinearMap.id ℂ E‖ ≤ 1 / 2
  filter_upwards [eigen_eventually (fun u => c.Ad (c.exp u)) (approach_id c) P
    (small_twist c)] with u hu
  intro q hq v h
  by_cases hv : v = 0
  · simp [hv]
  exact short_eigen c u q hq v h (hu q v hv h)

/-- Every neighborhood of the identity is revisited arbitrarily late
by a one-parameter group contained in a compact subgroup. -/
private theorem returns (K : Subgroup G) (hK : IsCompact (K : Set G))
    (X : E) (hX : X ∈ c.realLie K)
    (P : G → Prop) (hp : ∀ᶠ x in 𝓝 (1:G), P x) (M : ℝ) :
    ∃ t : ℝ, M < t ∧ P (c.exp (t • X)) := by
  let f := fun t : ℝ => c.exp (t • X)
  obtain ⟨a,_,ha⟩ := hK.exists_mapClusterPt_of_frequently
    (show ∃ᶠ t in atTop, f t ∈ (K : Set G) from (Eventually.of_forall hX).frequently)
  let U := interior {g | P g}
  have h₁ : (1:G) ∈ U := mem_interior_iff_mem_nhds.mpr hp
  have hi : ∀ᶠ g in 𝓝 a, a * g⁻¹ ∈ U := by
    apply (continuousAt_const.mul continuousAt_id.inv).eventually
    exact isOpen_interior.mem_nhds (by simpa using h₁)
  obtain ⟨s,hs⟩ := (ha.frequently hi).exists
  have hj : ∀ᶠ g in 𝓝 a, g * (f s)⁻¹ ∈ U :=
    (continuousAt_id.mul continuousAt_const).eventually (isOpen_interior.mem_nhds hs)
  obtain ⟨t,ht,ht'⟩ := ((ha.frequently hj).and_eventually (eventually_gt_atTop (M+s))).exists
  refine ⟨t-s,by linarith,?_⟩
  rw [sub_eq_add_neg,c.exp_add,neg_smul,expMinus]
  exact interior_subset ht

private theorem sep_fin (R : Set ℝ) (hR : R.Finite) (δ : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ r ∈ R, ∀ s ∈ R, r < s → δ < t*(s-r) := by
  apply hR.eventually_all.mpr
  intro r _
  apply hR.eventually_all.mpr
  intro s _
  by_cases h : r < s
  · filter_upwards [eventually_gt_atTop (δ / (s-r))] with t ht
    exact fun _ => (div_lt_iff₀ (sub_pos.mpr h)).mp ht
  · exact Eventually.of_forall fun _ ht => (h ht).elim

private def phase (t r : ℝ) : ℂ := (t:ℂ) * Complex.I * r

private def rounded (t r : ℝ) : ℤ := -(Complex.log_exp_exists (phase t r)).choose

private lemma log_phase (t r : ℝ) :
    Complex.log (Complex.exp (phase t r)) =
      ((t:ℂ)*r - (2*(Real.pi:ℂ))*rounded t r)*Complex.I := by
  rw [(Complex.log_exp_exists (phase t r)).choose_spec]
  unfold rounded phase
  push_cast
  ring

private lemma round_error (t r : ℝ) :
    |t*r - (2*Real.pi)*rounded t r| ≤ Real.pi := by
  have h : (Complex.log (Complex.exp (phase t r))).im =
      t*r - (2*Real.pi)*rounded t r := by
    rw [log_phase]
    simp
  rw [← h,Complex.log_im,abs_le]
  exact ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩

private lemma round_zero (t : ℝ) : rounded t 0 = 0 := by
  have h := round_error t 0
  simp only [mul_zero,zero_sub,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)] at h
  have e : |(rounded t 0 : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  rw [abs_lt] at e
  have a : -1 < rounded t 0 := by exact_mod_cast e.1
  have b : rounded t 0 < 1 := by exact_mod_cast e.2
  omega

private lemma round_order (t r s : ℝ) (h : 2*Real.pi < t*(s-r)) :
    rounded t r < rounded t s := by
  have h₁ := (abs_le.mp (round_error t r)).1
  have h₂ := (abs_le.mp (round_error t s)).2
  have k : (rounded t r : ℝ) < rounded t s := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2*Real.pi)
    linarith
  exact_mod_cast k

omit [FiniteDimensional ℂ E] in
private theorem real_smul (r : ℝ) (x : E) : (r : ℂ) • x = r • x := by
  change algebraMap ℝ ℂ r • x = r • x
  rw [← mul_one (algebraMap ℝ ℂ r), ← Algebra.smul_def, smul_assoc, one_smul]

private def corrected (A : E) (t : ℝ) (u : E) :=
  (2*(Real.pi:ℂ))⁻¹ • ((t:ℂ) • A + Complex.I • u)

omit [T2Space G] [FiniteDimensional ℂ E] in
private theorem correct_space (A : E) (t : ℝ) (u : E)
    (hu : c.exp u = c.exp (t • (Complex.I • A)))
    (hl : ∀ q : ℂ, q ≠ 0 → ∀ v : E,
      c.Ad (c.exp u) v = q • v → c.ad u v = Complex.log q • v)
    (r : ℝ) (v : E) (hv : c.ad A v = (r:ℂ) • v) :
    c.ad (corrected A t u) v = (rounded t r : ℂ) • v := by
  have ha : c.Ad (c.exp u) v = Complex.exp (phase t r) • v := by
    rw [hu,← real_smul]
    apply action_eigen
    rw [ExpChart.ad_smul,ExpChart.ad_smul,hv,smul_smul,smul_smul,phase,mul_assoc]
  have hb := hl _ (Complex.exp_ne_zero _) v ha
  rw [log_phase] at hb
  unfold corrected
  rw [ExpChart.ad_smul,bracketAdd,ExpChart.ad_smul,ExpChart.ad_smul,hv,hb,
    smul_smul,smul_smul,← add_smul,smul_smul]
  congr 1
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← mul_assoc Complex.I, mul_comm Complex.I, mul_assoc, Complex.I_mul_I]
  field_simp
  ring

private theorem correct_period (A : E) (t : ℝ) (u : E)
    (hu : c.exp u = c.exp (t • (Complex.I • A)))
    (hl : ∀ q : ℂ, q ≠ 0 → ∀ v : E,
      c.Ad (c.exp u) v = q • v → c.ad u v = Complex.log q • v) :
    c.exp ((2 * (Real.pi:ℂ) * Complex.I) • corrected A t u) = 1 := by
  let Y := t • (Complex.I • A)
  have hY : c.Ad (c.exp u) Y = (1:ℂ) • Y := by
    have h := action_eigen c Y Y 0 (by rw [zero_smul]; exact bracketSelf c Y)
    rw [hu]
    simpa only [Complex.exp_zero] using h
  have hz : c.ad (-u) Y = 0 := by
    have h := hl 1 one_ne_zero Y hY
    rw [Complex.log_one,zero_smul] at h
    rw [← neg_one_smul ℂ u,ExpChart.ad_smul,h,smul_zero]
  have he : (2 * (Real.pi:ℂ) * Complex.I) • corrected A t u = -u + Y := by
    have h : 2 * (Real.pi:ℂ) ≠ 0 := mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    unfold corrected Y
    rw [smul_smul,mul_comm _ Complex.I,mul_assoc,mul_inv_cancel₀ h,mul_one,
      smul_add,smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul,add_comm,
      smul_comm Complex.I (t:ℂ),real_smul]
  rw [he, exp_add_commuting c _ _ hz,expMinus,hu]
  exact inv_mul_cancel _

/-- In any compact imaginary direction we can approximate arbitrarily
large positive multiples by periods with integral adjoint weights. Every
original weight space is kept intact. The integers have exactly the
original strict ordering, including the position of weight zero. -/
theorem integral_direction (K : Subgroup G) (hK : IsCompact (K : Set G))
    (A : E) (hA : A ∈ (fun X : E => Complex.I • X) '' c.realLie K)
    (M ε : ℝ) (hε : 0 < ε) :
    ∃ (d : ℝ) (B : E) (m : ℝ → ℤ), M < d ∧ 0 < d ∧ ‖B - d • A‖ < ε ∧
      c.exp ((2 * (Real.pi:ℂ) * Complex.I) • B) = 1 ∧ m 0 = 0 ∧
      StrictMonoOn m (insert 0 {r : ℝ | (c.ad A).eigenspace (r:ℂ) ≠ ⊥}) ∧
      ∀ r : ℝ, (c.ad A).eigenspace (r:ℂ) ≤ (c.ad B).eigenspace (m r:ℂ) := by
  let R := insert (0:ℝ) {r : ℝ | (c.ad A).eigenspace (r:ℂ) ≠ ⊥}
  have hR : R.Finite := (realWeightDecomposition c K hK A hA).2.2.1.insert 0
  have hx : Complex.I • A ∈ c.realLie K := by
    obtain ⟨X,hX,h⟩ := hA
    rw [← h,smul_smul,Complex.I_mul_I,neg_one_smul]
    intro t
    rw [smul_neg,expMinus]
    exact K.inv_mem (hX t)
  let D := fun u : E => (2*(Real.pi:ℂ))⁻¹ • (Complex.I • u)
  have hd : Tendsto D (𝓝 (0:E)) (𝓝 (0:E)) := by
    have hc : Continuous D := by unfold D; fun_prop
    simpa only [D,smul_zero] using hc.tendsto 0
  have hs : Tendsto c.exp.symm (𝓝 (1:G)) (𝓝 (0:E)) := by
    have h := c.exp.symm.continuousAt (oneTarget c)
    simpa only [logOne] using h.tendsto
  have hp : ∀ᶠ g in 𝓝 (1:G), g ∈ c.exp.target ∧ ‖D (c.exp.symm g)‖ < ε ∧
      ∀ q : ℂ, q ≠ 0 → ∀ v : E, c.Ad (c.exp (c.exp.symm g)) v = q • v →
        c.ad (c.exp.symm g) v = Complex.log q • v := by
    filter_upwards [c.exp.open_target.mem_nhds (oneTarget c),
      Metric.tendsto_nhds.mp (hd.comp hs) ε hε,hs.eventually (local_log c)] with g hg h k
    exact ⟨hg,by simpa only [Function.comp_apply,dist_zero_right] using h,k⟩
  obtain ⟨T,hT⟩ := eventually_atTop.1 (sep_fin R hR (2*Real.pi))
  obtain ⟨t,ht,hg,hD,hl⟩ :=
    returns c K hK _ hx _ hp (max T (max 0 (M*(2*Real.pi))))
  let u := c.exp.symm (c.exp (t • Complex.I • A))
  have hu : c.exp u = c.exp (t • Complex.I • A) := c.exp.right_inv hg
  have hr : 0 < 2*Real.pi := by positivity
  obtain ⟨ht₁,ht'⟩ := max_lt_iff.mp ht
  obtain ⟨ht₂,ht₃⟩ := max_lt_iff.mp ht'
  refine ⟨t/(2*Real.pi),corrected A t u,rounded t,(lt_div_iff₀ hr).mpr ht₃,
    div_pos ht₂ hr,?_,correct_period c A t u hu hl,round_zero t,?_,?_⟩
  · have e : corrected A t u = (t / (2 * Real.pi)) • A + D u := by
      unfold corrected D
      rw [smul_add,smul_smul,← real_smul,Complex.ofReal_div,Complex.ofReal_mul,
        Complex.ofReal_ofNat,div_eq_inv_mul]
    rw [e,add_sub_cancel_left]
    exact hD
  · intro r r' s s' h
    exact round_order t r s (hT t ht₁.le r r' s s' h)
  · intro r v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    exact correct_space c A t u hu hl r v hv

end ComplexFiberBundle.Algebra.LieGroups.IntegralDirection
end
