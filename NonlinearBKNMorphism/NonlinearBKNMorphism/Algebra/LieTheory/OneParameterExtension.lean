import NonlinearBKNMorphism.Algebra.LieTheory.IdentityChartDifferential
import Mathlib.Tactic.FieldSimp

/-! Construction and uniqueness of the real one-parameter subgroup with
a prescribed tangent vector. The local equation is differentiated in the
identity chart, then extended by subdivision of the parameter. -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieGroups.RealCenter

lemma smallDivision (r : ℝ) (hr : 0 < r) (x : ℝ) :
    ∃ n : ℕ, 0 < n ∧ |x / (n : ℝ)| < r := by
  obtain ⟨n,hn⟩ := exists_nat_gt (|x|/r)
  have hp : (0 : ℝ) < n := lt_of_le_of_lt (by positivity : 0 ≤ |x|/r) hn
  refine ⟨n,by exact_mod_cast hp,?_⟩
  rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  linarith [(div_lt_iff₀ hr).mp hn]

lemma extendProperty (P : ℝ → Prop) (h : ∀ᶠ x in 𝓝 (0 : ℝ), P x)
    (ha : ∀ x y, P x → P y → P (x+y)) : ∀ x, P x := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  intro x
  obtain ⟨n,hn,hs⟩ := smallDivision r hr x
  have h0 : P 0 := h.self_of_nhds
  have hx : P (x/(n : ℝ)) := hb (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hs)
  have hmul (m : ℕ) : P ((m : ℝ)*(x/(n : ℝ))) := by
    induction m with
    | zero => simpa using h0
    | succ m ih => rw [Nat.cast_succ,add_mul,one_mul]; exact ha _ _ ih hx
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : (n : ℝ)*(x/(n : ℝ)) = x := by field_simp
  simpa only [e] using hmul n

lemma extendLocal {K : Type*} [Group K] (f : ℝ → K) (f0 : f 0 = 1)
    (h : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), f (p.1+p.2) = f p.1 * f p.2) :
    ∃ g : ℝ → K, g 0 = 1 ∧ (∀ x y, g (x+y) = g x * g y) ∧ g =ᶠ[𝓝 0] f := by
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨a,ha,has⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨b,hb,hbt⟩ := Metric.mem_nhds_iff.mp ht
  let r := min a b
  have hr : 0 < r := lt_min ha hb
  have localAdd (x y : ℝ) (hx : |x| < r) (hy : |y| < r) : f (x+y) = f x*f y := by
    apply hst (show (x,y) ∈ s ×ˢ t from ?_)
    constructor
    · apply has; rw [Metric.mem_ball,Real.dist_eq,sub_zero]; exact lt_of_lt_of_le hx (min_le_left _ _)
    · apply hbt; rw [Metric.mem_ball,Real.dist_eq,sub_zero]; exact lt_of_lt_of_le hy (min_le_right _ _)
  have localPow (x : ℝ) (n : ℕ) (hn : |(n : ℝ)*x| < r) : f ((n : ℝ)*x) = f x ^ n := by
    induction n with
    | zero => simp only [Nat.cast_zero,zero_mul,f0,pow_zero]
    | succ n ih =>
      rw [Nat.cast_succ,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1)] at hn
      have hx : |x| < r := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (abs_nonneg x)]
      have hn' : |(n : ℝ)*x| < r := by
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
        linarith [abs_nonneg x]
      rw [Nat.cast_succ,add_mul,one_mul,localAdd _ _ hn' hx,ih hn',pow_succ]
  have compatible (x : ℝ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
      (hx : |x/(m : ℝ)| < r) (hy : |x/(n : ℝ)| < r) :
      f (x/(m : ℝ)) ^ m = f (x/(n : ℝ)) ^ n := by
    have em : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have en : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    let z := x/((m : ℝ)*(n : ℝ))
    have h1 : (n : ℝ)*z = x/(m : ℝ) := by unfold z; field_simp
    have h2 : (m : ℝ)*z = x/(n : ℝ) := by unfold z; field_simp
    have e1 := localPow z n (by rw [h1]; exact hx)
    have e2 := localPow z m (by rw [h2]; exact hy)
    rw [h1] at e1
    rw [h2] at e2
    rw [e1,e2,← pow_mul,← pow_mul,Nat.mul_comm]
  choose N hN hsmall using smallDivision r hr
  let g : ℝ → K := fun x => f (x/(N x : ℝ)) ^ N x
  have value (x : ℝ) (n : ℕ) (hn : 0 < n) (hx : |x/(n : ℝ)| < r) :
      g x = f (x/(n : ℝ)) ^ n := compatible x _ _ (hN x) hn (hsmall x) hx
  have agree : g =ᶠ[𝓝 0] f := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with x hx
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hx
    simpa using value x 1 (by decide) (by simpa using hx)
  refine ⟨g,agree.eq_of_nhds.trans f0,?_,agree⟩
  intro x y
  obtain ⟨n,hn,hn'⟩ := smallDivision r hr (|x|+|y|)
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_div,abs_of_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg y)),abs_of_pos hp] at hn'
  have small (z : ℝ) (hz : |z| ≤ |x|+|y|) : |z/(n : ℝ)| < r := by
    rw [abs_div,abs_of_pos hp]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hz hp.le) hn'
  have hx := small x (le_add_of_nonneg_right (abs_nonneg y))
  have hy := small y (le_add_of_nonneg_left (abs_nonneg x))
  have hxy := small (x+y) (abs_add_le x y)
  have hc : Commute (f (x/(n : ℝ))) (f (y/(n : ℝ))) := by
    change f _ * f _ = f _ * f _
    rw [← localAdd _ _ hx hy,← localAdd _ _ hy hx,add_comm]
  rw [value x n hn hx,value y n hn hy,value (x+y) n hn hxy,add_div,
    localAdd _ _ hx hy,hc.mul_pow]

namespace Frame

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] (C : Frame K E)

def field (v x : E) : E := fderiv ℝ (fun y => C.mulC (x,y)) 0 v

lemma field_smooth (v : E) : ContDiffAt ℝ ∞ (C.field v) 0 :=
  (partialSmooth C.mulC C.smooth_mul).1.clm_apply contDiffAt_const

lemma field_zero (v : E) : C.field v 0 = v := by
  have e : (fun y => C.mulC (0,y)) =ᶠ[𝓝 0] id := by
    filter_upwards [C.read_pt] with y hy
    simp only [mulC,C.pt_zero,one_mul,hy,id_eq]
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) (0 : E)).congr_of_eventuallyEq e).fderiv
  exact congrArg (fun T : E →L[ℝ] E => T v) hd

/-- The differential of a quotient kills two equal left logarithmic velocities. -/
lemma cancelDifferential (v : E) : ∀ᶠ p : E × E in 𝓝 (0,0),
    HasFDerivAt C.ratio (fderiv ℝ C.ratio p) p ∧
    fderiv ℝ C.ratio p (C.field v p.1,C.field v p.2) = 0 := by
  have t1 : Tendsto Prod.fst (𝓝 ((0,0) : E × E)) (𝓝 0) := continuous_fst.tendsto _
  have t2 : Tendsto Prod.snd (𝓝 ((0,0) : E × E)) (𝓝 0) := continuous_snd.tendsto _
  have tm : Tendsto (fun p : E × E => C.pt p.1 * C.pt p.2) (𝓝 (0,0)) (𝓝 1) := by
    simpa only [Function.comp_def,one_mul] using (C.pt_lim.comp t1).mul (C.pt_lim.comp t2)
  have hm : ∀ᶠ x in 𝓝 (0 : E), ∀ᶠ y in 𝓝 (0 : E),
      C.pt (C.mulC (x,y)) = C.pt x * C.pt y := separate (tm.eventually C.pt_read)
  have hax : ∀ᶠ x in 𝓝 (0 : E),
      HasDerivAt (fun s : ℝ => C.mulC (x,s • v)) (C.field v x) 0 ∧
      C.mulC (x,(0 : ℝ) • v) = x ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), C.pt (C.mulC (x,s • v)) = C.pt x * C.pt (s • v) := by
    filter_upwards [(partialSmooth C.mulC C.smooth_mul).2,C.read_pt,hm] with x hd hx hh
    exact ⟨along hd (ray v) (zero_smul ℝ v),
      by simp only [zero_smul,mulC,C.pt_zero,mul_one,hx],(rayLimit v).eventually hh⟩
  filter_upwards [C.ratio_smooth,t1.eventually hax,t2.eventually hax] with p hp hx hy
  have h := (hp.differentiableAt (by simp)).hasFDerivAt
  refine ⟨h,?_⟩
  have hd := along h (hx.1.prodMk hy.1) (Prod.ext hx.2.1 hy.2.1)
  apply hd.unique
  have hc : HasDerivAt (fun _ : ℝ => C.ratio p) 0 0 := hasDerivAt_const ..
  apply hc.congr_of_eventuallyEq
  filter_upwards [hx.2.2,hy.2.2] with s hs ht
  simp only [ratio,hs,ht,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

structure Line (v : E) (f : ℝ → K) : Prop where
  zero : f 0 = 1
  add : ∀ x y, f (x+y) = f x * f y
  tend : Tendsto f (𝓝 0) (𝓝 1)
  deriv : HasDerivAt (fun s => C.read (f s)) v 0

variable [FiniteDimensional ℝ E]

lemma lineExists (v : E) : ∃ f : ℝ → K, C.Line v f ∧
    ContDiffAt ℝ ∞ (fun s => C.read (f s)) 0 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨u,u0,cu,du,su⟩ := integralCurve (C.field v) (C.field_smooth v)
  have tu : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [u0] using cu.tendsto 0
  let f : ℝ → K := fun t => C.pt (u t)
  have tf : Tendsto f (𝓝 0) (𝓝 1) := C.pt_lim.comp tu
  have f0 : f 0 = 1 := by simp only [f,u0,C.pt_zero]
  have ta : Tendsto (fun p : ℝ × ℝ => p.1+p.2) (𝓝 (0,0)) (𝓝 0) := by
    have h : Continuous (fun p : ℝ × ℝ => p.1 + p.2) := continuous_fst.add continuous_snd
    simpa only [zero_add] using h.tendsto ((0,0) : ℝ × ℝ)
  have ts : Tendsto Prod.snd (𝓝 ((0,0) : ℝ × ℝ)) (𝓝 0) := continuous_snd.tendsto _
  have t1 : Tendsto Prod.fst (𝓝 ((0,0) : ℝ × ℝ)) (𝓝 0) := continuous_fst.tendsto _
  let q (t s : ℝ) := C.ratio (u (t+s),u s)
  have dq : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), HasDerivAt (q p.1) 0 p.2 := by
    have t : Tendsto (fun p : ℝ × ℝ => (u (p.1+p.2),u p.2))
        (𝓝 (0,0)) (𝓝 (0,0)) := (tu.comp ta).prodMk_nhds (tu.comp ts)
    filter_upwards [ta.eventually du,ts.eventually du,t.eventually (C.cancelDifferential v)]
      with p h1 h2 h3
    have h4 := shiftDeriv h1 ((hasDerivAt_id' p.2).const_add p.1) rfl
    have h5 := along h3.1 (h4.prodMk h2) rfl
    rw [h3.2] at h5
    exact h5
  have hm : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), f (p.1+p.2) = f p.1 * f p.2 := by
    have tq : Tendsto (fun p : ℝ × ℝ => f (p.1+p.2) * (f p.2)⁻¹) (𝓝 (0,0)) (𝓝 1) := by
      simpa only [Function.comp_def,inv_one,one_mul] using (tf.comp ta).mul (tf.comp ts).inv
    have tp : Tendsto (fun p : ℝ × ℝ => f p.1) (𝓝 (0,0)) (𝓝 1) := tf.comp t1
    filter_upwards [constantNearPair (f := q) dq,tq.eventually C.pt_read,
      tp.eventually C.pt_read] with p he hq hp
    change C.read (f (p.1+p.2) * (f p.2)⁻¹) = C.read (f (p.1+0) * (f 0)⁻¹) at he
    rw [add_zero,f0,inv_one,mul_one] at he
    have h := congrArg C.pt he
    rw [hq,hp] at h
    exact mul_inv_eq_iff_eq_mul.mp h
  obtain ⟨g,g0,ga,ge⟩ := extendLocal f f0 hm
  have eq : (fun t => C.read (g t)) =ᶠ[𝓝 0] u := by
    filter_upwards [ge,tu.eventually C.read_pt] with t ht hu
    rw [ht]; exact hu
  have hd : HasDerivAt u v 0 := by
    simpa only [u0,C.field_zero] using du.self_of_nhds
  exact ⟨g,⟨g0,ga,tf.congr' ge.symm,hd.congr_of_eventuallyEq eq⟩,
    su.congr_of_eventuallyEq eq⟩

lemma lineODE {v : E} {f : ℝ → K} (hf : C.Line v f) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => C.read (f s))
      (C.field v (C.read (f t))) t := by
  have tv : Tendsto (fun s => C.read (f s)) (𝓝 0) (𝓝 0) := C.read_lim.comp hf.tend
  filter_upwards [tv.eventually (partialSmooth C.mulC C.smooth_mul).2,
    hf.tend.eventually C.pt_read] with t hm ht
  have hd := shiftDeriv hf.deriv ((hasDerivAt_id' t).sub_const t) (sub_self t)
  have h := along hm hd (by rw [sub_self,hf.zero,C.read_one])
  apply h.congr_of_eventuallyEq
  have ts : Tendsto (fun s : ℝ => s-t) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self] using (continuous_id.sub continuous_const).tendsto t
      (f := fun s => s-t)
  have tt : Tendsto (fun s : ℝ => f (s-t)) (𝓝 t) (𝓝 1) := hf.tend.comp ts
  filter_upwards [tt.eventually C.pt_read] with s hs
  change C.read (f s) = C.read (C.pt (C.read (f t)) * C.pt (C.read (f (s-t))))
  rw [ht,hs,← hf.add,add_comm t,sub_add_cancel]

lemma lineUnique {v : E} {f g : ℝ → K} (hf : C.Line v f) (hg : C.Line v g) : f = g := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let q (t : ℝ) := C.ratio (C.read (f t),C.read (g t))
  have t : Tendsto (fun s => (C.read (f s),C.read (g s))) (𝓝 0) (𝓝 (0,0)) :=
    (C.read_lim.comp hf.tend).prodMk_nhds (C.read_lim.comp hg.tend)
  have hd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt q 0 s := by
    filter_upwards [C.lineODE hf,C.lineODE hg,t.eventually (C.cancelDifferential v)]
      with s h1 h2 h3
    have h := along h3.1 (h1.prodMk h2) rfl
    rw [h3.2] at h
    exact h
  have tq : Tendsto (fun s => f s * (g s)⁻¹) (𝓝 0) (𝓝 1) := by
    simpa only [inv_one,one_mul] using hf.tend.mul hg.tend.inv
  have he : ∀ᶠ s in 𝓝 (0 : ℝ), f s = g s := by
    filter_upwards [constantNear hd,hf.tend.eventually C.pt_read,
      hg.tend.eventually C.pt_read,tq.eventually C.pt_read] with s hs h1 h2 h3
    simp only [q,ratio,h1,h2,hf.zero,hg.zero,C.read_one,C.pt_zero,inv_one,one_mul] at hs
    have h := congrArg C.pt hs
    rw [h3,C.pt_zero] at h
    exact mul_inv_eq_one.mp h
  exact funext (extendProperty (fun s => f s = g s) he (by
    intro x y hx hy
    rw [hf.add,hg.add,hx,hy]))

/-- The time-one value of the unique one-parameter group of velocity v. -/
def exponential (v : E) : K := (C.lineExists v).choose 1

theorem exponential_value {v : E} {f : ℝ → K} (hf : C.Line v f) :
    f 1 = C.exponential v := congrFun (C.lineUnique hf (C.lineExists v).choose_spec.1) 1

lemma exponential_line (v : E) : C.Line v (fun t : ℝ => C.exponential (t • v)) := by
  obtain ⟨f,hf,_⟩ := C.lineExists v
  have h (t : ℝ) : f t = C.exponential (t • v) := by
    have hd : HasDerivAt (fun s : ℝ => s*t) t 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const t
    have ht : Tendsto (fun s : ℝ => s*t) (𝓝 0) (𝓝 0) := by
      simpa only [zero_mul] using hd.continuousAt.tendsto
    have hline : C.Line (t • v) (fun s : ℝ => f (s*t)) := by
      refine ⟨by rw [zero_mul,hf.zero],?_,hf.tend.comp ht,?_⟩
      · intro a b; rw [add_mul,hf.add]
      · have d : HasDerivAt (fun s => C.read (f s)) v ((0 : ℝ)*t) := by
          rw [zero_mul]; exact hf.deriv
        simpa only [Function.comp_def] using d.scomp 0 hd
    simpa only [one_mul] using C.exponential_value hline
  rw [← funext h]
  exact hf

end Frame
end ComplexFiberBundle.Algebra.LieGroups.RealCenter
end
