import NonlinearBKNMorphism.Algebra.LieTheory.CartanExponentialImmersion
import Batteries.Tactic.OpenPrivate

/-!
# Normalized exponential chart for a finite-dimensional complex Lie group

The analytic linearization of squaring and the dyadic argument from
CartanExponentialImmersion apply near the identity of any such group.
Here we carry out the group-valued steps with just holomorphic multiplication,
so the construction works even when the group is disconnected.
-/

noncomputable section
open Filter IsManifold
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

namespace ComplexFiberBundle.Algebra.LieGroups

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open private cartanLocalProductDerivative cartanSmallSubdivision cartanDyadicLinear
  cartanInverseVelocity linearizeSquare
  from NonlinearBKNMorphism.Algebra.LieTheory.CartanExponentialImmersion

namespace GeneralExponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ,E) ∞ G]

private theorem localCoordinates (hG : HolMul E G) :
    ∃ e : OpenPartialHomeomorph G E,
      (1 : G) ∈ e.source ∧ e 1 = 0 ∧
      (∀ᶠ g in 𝓝 (1 : G), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e g) ∧
      (∀ᶠ x in 𝓝 (0 : E), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e.symm x) ∧
      (let m : E × E → E := fun p => e (e.symm p.1 * e.symm p.2)
       (∀ᶠ p in 𝓝 (0 : E × E), DifferentiableAt ℂ m p) ∧
       HasFDerivAt m (ContinuousLinearMap.fst ℂ E E +
         ContinuousLinearMap.snd ℂ E E) 0) := by
  let a := chartAt E (1 : G)
  have ha : (1 : G) ∈ a.source := mem_chart_source E (1 : G)
  let t : E ≃ₜ E := Homeomorph.addRight (-(a 1))
  let e : OpenPartialHomeomorph G E := a.trans t.toOpenPartialHomeomorph
  have he : (1 : G) ∈ e.source := ⟨ha,Set.mem_univ _⟩
  have he₀ : e 1 = 0 := add_neg_cancel (a 1)
  have ht₀ : (0 : E) ∈ e.target := by
    rw [← he₀]
    exact e.map_source he
  have hi₀ : e.symm 0 = 1 := by
    rw [← he₀,e.left_inv he]
  have dt : Differentiable ℂ (t : E → E) := by
    change Differentiable ℂ (fun x : E => x + -(a 1))
    exact differentiable_id.add (differentiable_const _)
  have ti : (t.symm : E → E) = fun x => x + a 1 := by
    funext x
    apply t.injective
    rw [t.apply_symm_apply]
    change x = x + a 1 + -(a 1)
    rw [add_assoc,add_neg_cancel,add_zero]
  have dti : Differentiable ℂ (t.symm : E → E) := by
    rw [ti]
    exact differentiable_id.add (differentiable_const _)
  have de : ∀ᶠ g in 𝓝 (1 : G), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e g := by
    filter_upwards [a.open_source.mem_nhds ha] with g hg
    have hca : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ a g :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (1 : G)) hg
    have da : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) a g :=
      hca.mdifferentiableAt (by simp)
    have dtg : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) t (a g) :=
      mdifferentiableAt_iff_differentiableAt.mpr (dt (a g))
    exact dtg.comp g da
  have di : ∀ᶠ x in 𝓝 (0 : E), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e.symm x := by
    filter_upwards [e.open_target.mem_nhds ht₀] with x hx
    have hax : t.symm x ∈ a.target := hx.2
    have hca : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ a.symm (t.symm x) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (1 : G)) hax
    have da : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) a.symm (t.symm x) :=
      hca.mdifferentiableAt (by simp)
    have dtx : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) t.symm x :=
      mdifferentiableAt_iff_differentiableAt.mpr (dti x)
    exact da.comp x dtx
  let P : E × E → G × G := fun p => (e.symm p.1,e.symm p.2)
  let b : E × E → G := fun p => e.symm p.1 * e.symm p.2
  let m : E × E → E := fun p => e (b p)
  have hf : Tendsto (fun p : E × E => p.1) (𝓝 0) (𝓝 0) :=
    continuous_fst.continuousAt
  have hs : Tendsto (fun p : E × E => p.2) (𝓝 0) (𝓝 0) :=
    continuous_snd.continuousAt
  have dP : ∀ᶠ p in 𝓝 (0 : E × E),
      MDifferentiableAt 𝓘(ℂ,E × E) ((𝓘(ℂ,E)).prod 𝓘(ℂ,E)) P p := by
    filter_upwards [hf.eventually di,hs.eventually di] with p h₁ h₂
    have df : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E)
        (fun q : E × E => q.1) p :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
    have ds : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E)
        (fun q : E × E => q.2) p :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
    exact (h₁.comp p df).prodMk (h₂.comp p ds)
  have db : ∀ᶠ p in 𝓝 (0 : E × E), MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) b p := by
    filter_upwards [dP] with p hp
    exact (hG (P p)).comp p hp
  have hb₀ : b 0 = 1 := by
    change e.symm 0 * e.symm 0 = 1
    rw [hi₀,one_mul]
  have hb : Tendsto b (𝓝 0) (𝓝 1) := by
    rw [← hb₀]
    exact db.self_of_nhds.continuousAt
  have dm : ∀ᶠ p in 𝓝 (0 : E × E), DifferentiableAt ℂ m p := by
    filter_upwards [db,hb.eventually de] with p hp hq
    exact mdifferentiableAt_iff_differentiableAt.mp (hq.comp p hp)
  refine ⟨e,he,he₀,de,di,dm,?_⟩
  apply cartanLocalProductDerivative m dm.self_of_nhds
  · filter_upwards [e.open_target.mem_nhds ht₀] with x hx
    change e (e.symm x * e.symm 0) = x
    rw [hi₀,mul_one,e.right_inv hx]
  · filter_upwards [e.open_target.mem_nhds ht₀] with x hx
    change e (e.symm 0 * e.symm x) = x
    rw [hi₀,one_mul,e.right_inv hx]

omit [FiniteDimensional ℂ E] [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ,E) ∞ G] in
/-- Subdivision of a complex one-parameter subgroup inside its defining ball. -/
private lemma subdivide (f : E → G) (r : ℝ)
    (hzero : f 0 = 1)
    (hadd : ∀ (X : E) (s t : ℂ), ‖s • X‖ < r → ‖t • X‖ < r →
      f ((s + t) • X) = f (s • X) * f (t • X))
    (X : E) (hx : ‖X‖ < r) (n : ℕ) (hn : n ≠ 0) :
    f X = f ((n : ℂ)⁻¹ • X) ^ n := by
  let Y := (n : ℂ)⁻¹ • X
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have he : (n : ℂ) • Y = X := smul_inv_smul₀ hn' X
  have hb (k : ℕ) (hk : k ≤ n) : ‖(k : ℂ) • Y‖ < r := by
    have hle : ‖(k : ℂ) • Y‖ ≤ ‖(n : ℂ) • Y‖ := by
      rw [norm_smul (k : ℂ) Y,norm_smul (n : ℂ) Y,
        Complex.norm_natCast,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (norm_nonneg Y)
    rw [he] at hle
    exact lt_of_le_of_lt hle hx
  have h₁ : ‖(1 : ℂ) • Y‖ < r := by
    simpa only [Nat.cast_one] using hb 1 (Nat.one_le_iff_ne_zero.mpr hn)
  have hp (k : ℕ) (hk : k ≤ n) : f ((k : ℂ) • Y) = f Y ^ k := by
    induction k with
    | zero => rw [Nat.cast_zero,zero_smul,hzero,pow_zero]
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      rw [Nat.cast_succ,hadd Y (k : ℂ) 1 (hb k hk') h₁,
        one_smul,ih hk',pow_succ]
  have h := hp n le_rfl
  rw [he] at h
  exact h

omit [IsManifold 𝓘(ℂ,E) ∞ G] in
/-- Extend the local exponential by subdivision and powers. -/
private theorem extendLineGerm (hG : HolMul E G)
    (f : E → G) (r : ℝ) (hr : 0 < r) (hzero : f 0 = 1)
    (hf : ∀ X : E, ‖X‖ < r → MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) f X)
    (hadd : ∀ (X : E) (s t : ℂ), ‖s • X‖ < r → ‖t • X‖ < r →
      f ((s + t) • X) = f (s • X) * f (t • X)) :
    ∃ F : E → G,
      (∀ X : E, ‖X‖ < r → F X = f X) ∧
      MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) F ∧ F 0 = 1 ∧
      (∀ (X : E) (s t : ℂ),
        F ((s + t) • X) = F (s • X) * F (t • X)) := by
  classical
  have small (X : E) : ∀ᶠ n : ℕ in atTop, ‖(n : ℂ)⁻¹ • X‖ < r :=
    cartanSmallSubdivision X hr
  have existsN (X : E) : ∃ n : ℕ, n ≠ 0 ∧ ‖(n : ℂ)⁻¹ • X‖ < r := by
    obtain ⟨n,hn,hx⟩ := ((eventually_gt_atTop (0 : ℕ)).and (small X)).exists
    exact ⟨n,hn.ne',hx⟩
  let N : E → ℕ := fun X => Classical.choose (existsN X)
  let F : E → G := fun X => f ((N X : ℂ)⁻¹ • X) ^ N X
  have rep (X : E) (n : ℕ) (hn : n ≠ 0) (hx : ‖(n : ℂ)⁻¹ • X‖ < r) :
      F X = f ((n : ℂ)⁻¹ • X) ^ n := by
    let m := N X
    have hm : m ≠ 0 ∧ ‖(m : ℂ)⁻¹ • X‖ < r := Classical.choose_spec (existsN X)
    change f ((m : ℂ)⁻¹ • X) ^ m = _
    rw [subdivide f r hzero hadd _ hm.2 n hn,
      subdivide f r hzero hadd _ hx m hm.1,
      ← pow_mul,← pow_mul,smul_comm (n : ℂ)⁻¹ (m : ℂ)⁻¹ X,Nat.mul_comm n m]
  have localEq (X : E) (hx : ‖X‖ < r) : F X = f X := by
    have h : ‖((1 : ℕ) : ℂ)⁻¹ • X‖ < r := by
      simpa only [Nat.cast_one,inv_one,one_smul] using hx
    simpa only [Nat.cast_one,inv_one,one_smul,pow_one] using
      rep X 1 one_ne_zero h
  have hFzero : F 0 = 1 := (localEq 0 (by simpa only [norm_zero] using hr)).trans hzero
  have powers (n : ℕ) : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (fun g : G => g ^ n) := by
    induction n with
    | zero =>
      simp only [pow_zero]
      exact mdifferentiable_const
    | succ n ih =>
      simp only [pow_succ]
      have hp : MDifferentiable 𝓘(ℂ,E) ((𝓘(ℂ,E)).prod 𝓘(ℂ,E))
          (fun x : G => (x ^ n,x)) := by
        intro g
        have di : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) (id : G → G) g :=
          mdifferentiableAt_id
        exact (ih g).prodMk di
      have hm : MDifferentiable ((𝓘(ℂ,E)).prod 𝓘(ℂ,E)) 𝓘(ℂ,E)
          (fun p : G × G => p.1 * p.2) := hG
      exact hm.comp hp
  have dF : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) F := by
    intro X
    obtain ⟨n,hn,hx⟩ := existsN X
    let u : E →L[ℂ] E := (n : ℂ)⁻¹ • ContinuousLinearMap.id ℂ E
    have du : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) u X :=
      mdifferentiableAt_iff_differentiableAt.mpr u.differentiableAt
    have hu : ‖u X‖ < r := hx
    have dh : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E)
        (fun Y : E => f (u Y) ^ n) X :=
      (powers n (f (u X))).comp X ((hf (u X) hu).comp X du)
    apply dh.congr_of_eventuallyEq
    filter_upwards [u.continuous.continuousAt.norm.eventually (Iio_mem_nhds hu)] with Y hY
    exact rep Y n hn hY
  have addF (X : E) (s t : ℂ) :
      F ((s + t) • X) = F (s • X) * F (t • X) := by
    obtain ⟨n,hn,hs,ht,hu⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      ((small (s • X)).and ((small (t • X)).and (small ((s + t) • X))))).exists
    rw [rep _ n hn.ne' hu,rep _ n hn.ne' hs,rep _ n hn.ne' ht]
    let Y := (n : ℂ)⁻¹ • X
    have scale (a : ℂ) : (n : ℂ)⁻¹ • (a • X) = a • Y :=
      smul_comm (n : ℂ)⁻¹ a X
    rw [scale s] at hs
    rw [scale t] at ht
    have hc : Commute (f (s • Y)) (f (t • Y)) := by
      change f (s • Y) * f (t • Y) = f (t • Y) * f (s • Y)
      rw [← hadd Y s t hs ht,← hadd Y t s ht hs,add_comm s t]
    rw [scale (s + t),scale s,scale t,hadd Y s t hs ht,hc.mul_pow]
  exact ⟨F,localEq,dF,hFzero,addF⟩

omit [IsManifold 𝓘(ℂ,E) ∞ G] in
/-- In a chart conjugating squaring to doubling, dyadic points
commute and the identity theorem gives addition along complex lines. -/
private theorem lineProduct (hG : HolMul E G)
    (e : OpenPartialHomeomorph E G) (hs : (0 : E) ∈ e.source)
    (hz : e 0 = 1)
    (hsq : ∀ᶠ x in 𝓝 (0 : E), e ((2 : ℂ) • x) = e x ^ 2)
    (hd : ∀ᶠ p in 𝓝 (0 : E × E), DifferentiableAt ℂ
      (fun q : E × E => e.symm (e q.1 * e q.2)) p) :
    ∃ r : ℝ, 0 < r ∧ ∀ (X : E) (s t : ℂ),
      ‖s • X‖ < r → ‖t • X‖ < r →
      e ((s + t) • X) = e (s • X) * e (t • X) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let m : E × E → E := fun p => e.symm (e p.1 * e p.2)
  have hm₀ : m 0 = 0 := by
    change e.symm (e 0 * e 0) = 0
    rw [hz,one_mul,← hz,e.left_inv hs]
  have dm : HasFDerivAt m (ContinuousLinearMap.fst ℂ E E +
      ContinuousLinearMap.snd ℂ E E) 0 := by
    apply cartanLocalProductDerivative m hd.self_of_nhds
    · filter_upwards [e.open_source.mem_nhds hs] with x hx
      change e.symm (e x * e 0) = x
      rw [hz,mul_one,e.left_inv hx]
    · filter_upwards [e.open_source.mem_nhds hs] with x hx
      change e.symm (e 0 * e x) = x
      rw [hz,one_mul,e.left_inv hx]
  have ht₀ : (1 : G) ∈ e.target := by
    rw [← hz]
    exact e.map_source hs
  have te : Tendsto e (𝓝 (0 : E)) (𝓝 (1 : G)) := by
    rw [← hz]
    exact e.continuousAt hs
  have tf : Tendsto (fun p : E × E => p.1) (𝓝 0) (𝓝 0) :=
    continuous_fst.continuousAt
  have ts : Tendsto (fun p : E × E => p.2) (𝓝 0) (𝓝 0) :=
    continuous_snd.continuousAt
  have tp : Tendsto (fun p : E × E => (e p.1,e p.2))
      (𝓝 0) (𝓝 ((1 : G),1)) :=
    (te.comp tf).prodMk_nhds (te.comp ts)
  have tg : Tendsto (fun p : E × E => e p.1 * e p.2)
      (𝓝 0) (𝓝 (1 : G)) := by
    have tmul : Tendsto (fun p : G × G => p.1 * p.2)
        (𝓝 ((1 : G),1)) (𝓝 ((1 : G) * 1)) :=
      (hG ((1 : G),1)).continuousAt
    rw [one_mul] at tmul
    exact tmul.comp tp
  have tm : Tendsto m (𝓝 0) (𝓝 0) := by
    rw [← hm₀]
    exact dm.continuousAt
  have t2m : Tendsto (fun p : E × E => (2 : ℂ) • m p)
      (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using
      (tendsto_const_nhds (x := (2 : ℂ))).smul tm
  have good : ∀ᶠ p in 𝓝 (0 : E × E),
      DifferentiableAt ℂ m p ∧ e (m p) = e p.1 * e p.2 ∧
      e ((2 : ℂ) • p.1) = e p.1 ^ 2 ∧
      (Commute (e p.1) (e p.2) →
        m ((2 : ℂ) • p) = (2 : ℂ) • m p) := by
    filter_upwards [hd,tg.eventually (e.open_target.mem_nhds ht₀),
      tf.eventually hsq,ts.eventually hsq,tm.eventually hsq,
      t2m.eventually (e.open_source.mem_nhds hs)] with p dp hp h₁ h₂ h₃ h₄
    have hrep : e (m p) = e p.1 * e p.2 := e.right_inv hp
    refine ⟨dp,hrep,h₁,?_⟩
    intro hc
    change e.symm (e ((2 : ℂ) • p.1) * e ((2 : ℂ) • p.2)) = _
    rw [h₁,h₂,← hc.mul_pow,← hrep,← h₃,e.left_inv h₄]
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp good
  have inside {x y : E} (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
      (x,y) ∈ Metric.ball (0 : E × E) r := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt hx hy
  have hr₀ : ‖(0 : E)‖ < r := by simpa only [norm_zero] using hr
  have double (x : E) (hx : ‖x‖ < r) : e ((2 : ℂ) • x) = e x ^ 2 :=
    (hball (inside hx hr₀)).2.2.1
  let d : ℂ := (2 : ℂ)⁻¹
  have hd₀ : d ≠ 0 := by norm_num [d]
  have hdn : ‖d‖ < 1 := by norm_num [d,norm_inv]
  have shrink (x : E) (hx : ‖x‖ < r) (n : ℕ) : ‖d^n • x‖ < r := by
    have hn : ‖d^n‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg d) hdn.le
    rw [norm_smul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg x) hn) hx
  have cancel (n : ℕ) : (2 : ℂ) * d^(n+1) = d^n := by
    rw [pow_succ',← mul_assoc,
      show (2 : ℂ) * d = 1 from mul_inv_cancel₀ (by norm_num),one_mul]
  have commute (x : E) (hx : ‖x‖ < r) (n : ℕ) :
      Commute (e x) (e (d^n • x)) := by
    have powers (k : ℕ) : e x = e (d^k • x) ^ (2^k : ℕ) := by
      induction k with
      | zero => rw [pow_zero,pow_zero,one_smul,pow_one]
      | succ k ih =>
        have h := double _ (shrink x hx (k+1))
        rw [← mul_smul,cancel k] at h
        rw [pow_succ' (2 : ℕ) k,pow_mul,← h]
        exact ih
    rw [powers n]
    exact (Commute.refl _).pow_left _
  have dyadic (x : E) (hx : ‖x‖ < r) (n : ℕ) :
      m (x,d^n • x) = x + d^n • x := by
    let p : E × E := (x,d^n • x)
    change m p = (ContinuousLinearMap.fst ℂ E E +
      ContinuousLinearMap.snd ℂ E E) p
    apply cartanDyadicLinear m _ hm₀ dm p
    intro k
    have ha := shrink x hx (k+1)
    have hb := shrink (d^n • x) (shrink x hx n) (k+1)
    have hc : Commute (e (d^(k+1) • x))
        (e (d^(k+1) • (d^n • x))) := by
      rw [smul_comm (d^(k+1)) (d^n) x]
      exact commute _ ha n
    have h := (hball (inside ha hb)).2.2.2 hc
    change m ((2 : ℂ) • (d^(k+1) • p)) = (2 : ℂ) • m (d^(k+1) • p) at h
    rw [← mul_smul,cancel k] at h
    exact h.symm
  have line (x : E) (hx : ‖x‖ < r) (hne : x ≠ 0)
      (z : ℂ) (hz' : ‖z • x‖ < r) : m (x,z • x) = x + z • x := by
    let U := Metric.ball (0 : ℂ) (r / ‖x‖)
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hne
    have hu : IsOpen U := Metric.isOpen_ball
    have hmem (w : ℂ) : w ∈ U ↔ ‖w • x‖ < r := by
      simp only [U,Metric.mem_ball,dist_zero_right,lt_div_iff₀ hxpos,norm_smul]
    have hzero : (0 : ℂ) ∈ U := Metric.mem_ball_self (div_pos hr hxpos)
    have ds (w : ℂ) : DifferentiableAt ℂ (fun a : ℂ => a • x) w :=
      ((hasDerivAt_id' w).smul_const x).differentiableAt
    have dc (w : ℂ) : DifferentiableAt ℂ (fun _ : ℂ => x) w :=
      differentiable_const x w
    have df : DifferentiableOn ℂ (fun w : ℂ => m (x,w • x)) U := by
      intro w hw
      have dp : DifferentiableAt ℂ (fun a : ℂ => (x,a • x)) w :=
        (dc w).prodMk (ds w)
      have dh : DifferentiableAt ℂ m (x,w • x) :=
        (hball (inside hx ((hmem w).mp hw))).1
      exact (dh.comp w dp).differentiableWithinAt
    have dg : DifferentiableOn ℂ (fun w : ℂ => x + w • x) U := by
      intro w _
      exact ((dc w).add (ds w)).differentiableWithinAt
    have hseq : Tendsto (fun n : ℕ => d^n) atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one hdn,?_⟩
      exact Eventually.of_forall fun n => show d^n ≠ 0 from pow_ne_zero n hd₀
    have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), m (x,w • x) = x + w • x := by
      intro h
      obtain ⟨n,hn⟩ := (hseq.eventually h).exists
      exact hn (dyadic x hx n)
    have heq : Set.EqOn (fun w : ℂ => m (x,w • x))
        (fun w : ℂ => x + w • x) U :=
      (df.analyticOnNhd hu).eqOn_of_preconnected_of_frequently_eq
        (dg.analyticOnNhd hu) (convex_ball (0 : ℂ) _).isPreconnected hzero hfreq
    exact heq ((hmem z).mpr hz')
  refine ⟨r,hr,?_⟩
  intro X s t h₁ h₂
  by_cases hs₀ : s = 0
  · rw [hs₀,zero_add,zero_smul,hz,one_mul]
  by_cases hx₀ : X = 0
  · rw [hx₀,smul_zero,smul_zero,smul_zero,hz,one_mul]
  have he : (t / s) • (s • X) = t • X := by
    rw [smul_smul,div_mul_cancel₀ _ hs₀]
  have hb : ‖(t / s) • (s • X)‖ < r := by rw [he]; exact h₂
  have ha := line (s • X) h₁ (smul_ne_zero hs₀ hx₀) (t / s) hb
  rw [he] at ha
  have hrep : e (m (s • X,t • X)) = e (s • X) * e (t • X) :=
    (hball (inside h₁ h₂)).2.1
  rw [add_smul,← ha,hrep]

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [ChartedSpace E G] [IsManifold 𝓘(ℂ,E) ∞ G] in
/-- Restrict mutually inverse germs to open sets while retaining the
specified functions everywhere, in particular the global exponential. -/
private lemma germChart (f : E → G) (l : G → E)
    (hf : Continuous f) (hz : f 0 = 1)
    (hl : ∀ᶠ x in 𝓝 (0 : E), l (f x) = x)
    (hr : ∀ᶠ y in 𝓝 (1 : G), f (l y) = y ∧ ContinuousAt l y) :
    ∃ e : OpenPartialHomeomorph E G, (0 : E) ∈ e.source ∧
      (e : E → G) = f ∧ (e.symm : G → E) = l := by
  let U := interior {x : E | l (f x) = x}
  let V := interior {y : G | f (l y) = y ∧ ContinuousAt l y}
  have hu : IsOpen U := isOpen_interior
  have hv : IsOpen V := isOpen_interior
  have hu₀ : (0 : E) ∈ U := mem_interior_iff_mem_nhds.mpr hl
  have hv₁ : (1 : G) ∈ V := mem_interior_iff_mem_nhds.mpr hr
  have left (x : E) (hx : x ∈ U) : l (f x) = x := interior_subset hx
  have right (y : G) (hy : y ∈ V) : f (l y) = y ∧ ContinuousAt l y :=
    interior_subset hy
  have ht : IsOpen (V ∩ l ⁻¹' U) := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    filter_upwards [hv.mem_nhds hy.1,
      (right y hy.1).2.eventually (hu.mem_nhds hy.2)] with z hz' hz''
    exact ⟨hz',hz''⟩
  let e : OpenPartialHomeomorph E G :=
    { toFun := f
      invFun := l
      source := U ∩ f ⁻¹' V
      target := V ∩ l ⁻¹' U
      map_source' := by
        intro x hx
        refine ⟨hx.2,?_⟩
        change l (f x) ∈ U
        rw [left x hx.1]
        exact hx.1
      map_target' := by
        intro y hy
        refine ⟨hy.2,?_⟩
        change f (l y) ∈ V
        rw [(right y hy.1).1]
        exact hy.1
      left_inv' := fun x hx => left x hx.1
      right_inv' := fun y hy => (right y hy.1).1
      open_source := hu.inter (hv.preimage hf)
      open_target := ht
      continuousOn_toFun := hf.continuousOn
      continuousOn_invFun := fun y hy => (right y hy.1).2.continuousWithinAt }
  refine ⟨e,⟨hu₀,?_⟩,rfl,rfl⟩
  change f 0 ∈ V
  rw [hz]
  exact hv₁

/-- Normalize the tangent map by the derivative of the local inverse. -/
private theorem normalize (hG : HolMul E G)
    (e : OpenPartialHomeomorph E G) (hs : (0 : E) ∈ e.source)
    (hz : e 0 = 1)
    (de : ∀ᶠ x in 𝓝 (0 : E), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e x)
    (di : ∀ᶠ y in 𝓝 (1 : G), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e.symm y)
    (hsq : ∀ᶠ x in 𝓝 (0 : E), e ((2 : ℂ) • x) = e x ^ 2) :
    ∃ q : OpenPartialHomeomorph E G,
      (0 : E) ∈ q.source ∧ q 0 = 1 ∧
      MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) q ∧
      (∀ᶠ y in 𝓝 (1 : G), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) q.symm y) ∧
      (∀ (X : E) (s t : ℂ), q ((s+t) • X) = q (s • X) * q (t • X)) ∧
      (∀ X : E, chartD E E q 0 X = X) := by
  have ht : (1 : G) ∈ e.target := by
    rw [← hz]
    exact e.map_source hs
  have iz : e.symm 1 = 0 := by rw [← hz,e.left_inv hs]
  let b : E × E → G := fun p => e p.1 * e p.2
  have tf : Tendsto (fun p : E × E => p.1) (𝓝 0) (𝓝 0) :=
    continuous_fst.continuousAt
  have ts : Tendsto (fun p : E × E => p.2) (𝓝 0) (𝓝 0) :=
    continuous_snd.continuousAt
  have db : ∀ᶠ p in 𝓝 (0 : E × E),
      MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) b p := by
    filter_upwards [tf.eventually de,ts.eventually de] with p h₁ h₂
    have df : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E)
        (fun a : E × E => a.1) p :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
    have ds : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E)
        (fun a : E × E => a.2) p :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
    exact (hG (e p.1,e p.2)).comp p ((h₁.comp p df).prodMk (h₂.comp p ds))
  have bz : b 0 = 1 := by
    change e 0 * e 0 = 1
    rw [hz,one_mul]
  have tb : Tendsto b (𝓝 0) (𝓝 1) := by
    rw [← bz]
    exact db.self_of_nhds.continuousAt
  have dm : ∀ᶠ p in 𝓝 (0 : E × E), DifferentiableAt ℂ
      (fun a : E × E => e.symm (e a.1 * e a.2)) p := by
    filter_upwards [db,tb.eventually di] with p hp hq
    exact mdifferentiableAt_iff_differentiableAt.mp (hq.comp p hp)
  obtain ⟨r,hr,hadd⟩ := lineProduct hG e hs hz hsq dm
  obtain ⟨s,hs',hds⟩ := Metric.mem_nhds_iff.mp de
  let R := min r s
  have hR : 0 < R := lt_min hr hs'
  have hdR (X : E) (hx : ‖X‖ < R) :
      MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e X := by
    apply hds
    rw [Metric.mem_ball,dist_zero_right]
    exact lt_of_lt_of_le hx (min_le_right r s)
  have haR (X : E) (u v : ℂ) (hu : ‖u • X‖ < R) (hv : ‖v • X‖ < R) :
      e ((u+v) • X) = e (u • X) * e (v • X) :=
    hadd X u v (lt_of_lt_of_le hu (min_le_left r s))
      (lt_of_lt_of_le hv (min_le_left r s))
  obtain ⟨H,hHe,dH,hH₀,hHa⟩ :=
    extendLineGerm hG e R hR hz hdR haR
  have hlocal : H =ᶠ[𝓝 (0 : E)] e := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) hR] with x hx
    exact hHe x (by simpa only [Metric.mem_ball,dist_zero_right] using hx)
  let A : E →L[ℂ] E := chartD E E e 0
  let B : E →L[ℂ] E := chartD E E e.symm 1
  have ab (X : E) : A (B X) = X := by
    have hde : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e (e.symm 1) := by
      rw [iz]
      exact de.self_of_nhds
    have hi : (e : E → G) ∘ e.symm =ᶠ[𝓝 (1 : G)] id := by
      filter_upwards [e.open_target.mem_nhds ht] with y hy
      exact e.right_inv hy
    have h := cartanInverseVelocity e.symm e (1 : G) di.self_of_nhds hde hi X
    rw [iz] at h
    exact h
  have ba (X : E) : B (A X) = X := by
    have hdi : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e.symm (e 0) := by
      rw [hz]
      exact di.self_of_nhds
    have hi : (e.symm : G → E) ∘ e =ᶠ[𝓝 (0 : E)] id := by
      filter_upwards [e.open_source.mem_nhds hs] with x hx
      exact e.left_inv hx
    have h := cartanInverseVelocity e e.symm (0 : E) de.self_of_nhds hdi hi X
    rw [hz] at h
    exact h
  let F : E → G := fun X => H (B X)
  let l : G → E := fun y => A (e.symm y)
  have dB (X : E) : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) B X :=
    mdifferentiableAt_iff_differentiableAt.mpr B.differentiableAt
  have dF : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) F :=
    fun X => (dH (B X)).comp X (dB X)
  have dl : ∀ᶠ y in 𝓝 (1 : G), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) l y := by
    filter_upwards [di] with y hy
    have dA : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) A (e.symm y) :=
      mdifferentiableAt_iff_differentiableAt.mpr A.differentiableAt
    exact dA.comp y hy
  have fz : F 0 = 1 := by
    change H (B 0) = 1
    rw [map_zero,hH₀]
  have tB : Tendsto B (𝓝 (0 : E)) (𝓝 (0 : E)) := by
    simpa only [map_zero] using B.continuous.continuousAt.tendsto (x := (0 : E))
  have ti : Tendsto e.symm (𝓝 (1 : G)) (𝓝 (0 : E)) := by
    rw [← iz]
    exact e.continuousAt_symm ht
  have hl : ∀ᶠ x in 𝓝 (0 : E), l (F x) = x := by
    filter_upwards [tB.eventually hlocal,tB.eventually
      (e.open_source.mem_nhds hs)] with x hx hy
    change A (e.symm (H (B x))) = x
    rw [hx,e.left_inv hy,ab]
  have hright : ∀ᶠ y in 𝓝 (1 : G), F (l y) = y ∧ ContinuousAt l y := by
    filter_upwards [ti.eventually hlocal,e.open_target.mem_nhds ht,dl]
      with y hy hy' hdy
    refine ⟨?_,hdy.continuousAt⟩
    change H (B (A (e.symm y))) = y
    rw [ba,hy,e.right_inv hy']
  obtain ⟨q,hq,hqF,hql⟩ := germChart F l dF.continuous fz hl hright
  refine ⟨q,hq,?_⟩
  rw [hqF,hql]
  refine ⟨fz,dF,dl,?_,?_⟩
  · intro X u v
    change H (B ((u+v) • X)) = H (B (u • X)) * H (B (v • X))
    rw [map_smul,map_smul,map_smul,hHa]
  · intro X
    have heq : F =ᶠ[𝓝 (0 : E)] (e : E → G) ∘ B := by
      filter_upwards [tB.eventually hlocal] with x hx
      exact hx
    have he : chartD E E F 0 = chartD E E ((e : E → G) ∘ B) 0 := by
      unfold chartD
      apply Filter.EventuallyEq.mfderiv_eq
      exact heq
    have hde : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) e (B 0) := by
      rw [map_zero]
      exact de.self_of_nhds
    have hc : chartD E E ((e : E → G) ∘ B) 0 X =
        chartD E E e (B 0) (chartD E E B 0 X) := by
      unfold chartD
      rw [mfderiv_comp (0 : E) hde (dB 0)]
      rfl
    have hb : chartD E E B 0 X = B X := by
      unfold chartD
      rw [mfderiv_eq_fderiv,B.hasFDerivAt.fderiv]
      rfl
    rw [he,hc,map_zero,hb]
    exact ab X

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- Linearization of the square map in a centered atlas. -/
private theorem exponential (hG : HolMul E G) :
    ∃ q : OpenPartialHomeomorph E G,
      (0 : E) ∈ q.source ∧ q 0 = 1 ∧
      MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) q ∧
      (∀ᶠ y in 𝓝 (1 : G), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) q.symm y) ∧
      (∀ (X : E) (s t : ℂ), q ((s+t) • X) = q (s • X) * q (t • X)) ∧
      (∀ X : E, chartD E E q 0 X = X) := by
  obtain ⟨e,he,ez,de,di,dm,dm₀⟩ := localCoordinates hG
  let m := fun p : E × E => e (e.symm p.1 * e.symm p.2)
  let s := fun x : E => m (x,x)
  have iz : e.symm 0 = 1 := by rw [← ez,e.left_inv he]
  have ht : 0 ∈ e.target := by rw [← ez]; exact e.map_source he
  have sz : s 0 = 0 := by simp only [s,m,iz,one_mul,ez]
  have ds : HasFDerivAt s ((2 : ℂ) • ContinuousLinearMap.id ℂ E) 0 := by
    have δ := (hasFDerivAt_id (𝕜 := ℂ) (0 : E)).prodMk (hasFDerivAt_id (𝕜 := ℂ) (0 : E))
    refine (dm₀.comp (f := fun x => (x,x)) (0 : E) δ).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro u
    exact (two_smul ℂ u).symm
  have hs : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ s x := by
    have t : Tendsto (fun x : E => (x,x)) (𝓝 0) (𝓝 (0 : E × E)) :=
      continuousAt_id.prodMk_nhds continuousAt_id
    filter_upwards [t.eventually dm] with x hx
    exact hx.comp (f := fun x => (x,x)) x (differentiableAt_id.prodMk differentiableAt_id)
  obtain ⟨l,hl,lz,li,dl,dl',eq⟩ := linearizeSquare s sz ds hs
  have lt : 0 ∈ l.target := by rw [← lz]; exact l.map_source hl
  have tli : Tendsto l.symm (𝓝 0) (𝓝 0) := by
    simpa only [li] using (l.symm.continuousAt lt).tendsto
  have te : Tendsto e (𝓝 1) (𝓝 0) := by
    simpa only [ez] using (e.continuousAt he).tendsto
  have ts : Tendsto s (𝓝 0) (𝓝 0) := by simpa only [sz] using ds.continuousAt.tendsto
  let b := fun x : E => e.symm x * e.symm x
  have tb : Tendsto b (𝓝 0) (𝓝 1) := by
    have diff := (hG (e.symm 0,e.symm 0)).comp (0 : E)
      (di.self_of_nhds.prodMk di.self_of_nhds)
    have c : ContinuousAt b 0 := diff.continuousAt
    simpa only [b,iz,one_mul] using c.tendsto
  refine normalize hG (l.symm.trans e.symm)
    ⟨lt,by change l.symm 0 ∈ e.target; rw [li]; exact ht⟩
    (by rw [OpenPartialHomeomorph.trans_apply,li,iz]) ?_ ?_ ?_
  · filter_upwards [tli.eventually di,dl'] with x hx dx
    exact hx.comp x (mdifferentiableAt_iff_differentiableAt.mpr dx)
  · filter_upwards [te.eventually dl,de] with x hx dx
    exact (mdifferentiableAt_iff_differentiableAt.mpr hx).comp x dx
  · filter_upwards [l.open_target.mem_nhds lt,tli.eventually eq,
      tli.eventually (ts.eventually (l.open_source.mem_nhds hl)),
      tli.eventually (tb.eventually (e.open_source.mem_nhds he))] with x hx hx' hs' hb'
    rw [l.right_inv hx] at hx'
    rw [OpenPartialHomeomorph.trans_apply,OpenPartialHomeomorph.trans_apply,
      ← hx',l.left_inv hs',sq]
    exact e.left_inv hb'

end GeneralExponential

/-- The global holomorphic exponential, normalized in the given Lie group
coordinates. Its local inverse is holomorphic near the identity. -/
theorem generalExponentialChart (E : Type*) (G : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℂ,E) ∞ G] :
    ∃ c : ExpChart G E, (∀ X, chartD E E c.exp 0 X = X) ∧
      MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp ∧
      (∀ᶠ y in 𝓝 (1 : G), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) c.exp.symm y) ∧
      (∀ (X : E) (s t : ℂ), c.exp ((s+t) • X) = c.exp (s • X) * c.exp (t • X)) := by
  have hG : HolMul E G :=
    (contMDiff_mul (I := 𝓘(ℂ,E)) (n := ∞)).mdifferentiable (by simp)
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨q,hs,hz,dq,di,add,d⟩ := GeneralExponential.exponential hG
  have ar (X : E) (s t : ℝ) : q ((s+t) • X) = q (s • X) * q (t • X) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (s+t), RCLike.real_smul_eq_coe_smul (K := ℂ) s,
       RCLike.real_smul_eq_coe_smul (K := ℂ) t, RCLike.ofReal_add]
    exact add X (s : ℂ) (t : ℂ)
  have prod (g : G) : ∀ᶠ p in 𝓝 (0 : E × E),
      DifferentiableAt ℂ (chartProduct q g) p := by
    let k := fun p : E × E => g * q p.1 * g⁻¹ * q p.2
    have mk {a b : E × E → G} {p : E × E}
        (da : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) a p)
        (db : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) b p) :
        MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) (fun x => a x * b x) p :=
      (hG (a p,b p)).comp p (da.prodMk db)
    have dk : MDifferentiable 𝓘(ℂ,E × E) 𝓘(ℂ,E) k := by
      intro p
      have df : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) (fun x : E × E => x.1) p :=
        mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
      have ds : MDifferentiableAt 𝓘(ℂ,E × E) 𝓘(ℂ,E) (fun x : E × E => x.2) p :=
        mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
      exact mk (mk (mk mdifferentiableAt_const ((dq p.1).comp p df))
        mdifferentiableAt_const) ((dq p.2).comp p ds)
    have tk : Tendsto k (𝓝 0) (𝓝 1) := by
      have e : k 0 = 1 := by simp [k,hz]
      simpa only [e] using (dk 0).continuousAt.tendsto
    filter_upwards [tk.eventually di] with p hp
    exact mdifferentiableAt_iff_differentiableAt.mp (hp.comp p (dk p))
  have reg (g : G) : ∀ᶠ p in 𝓝 (0 : E × E),
      DifferentiableAt ℂ (chartProduct q g) p ∧
      DifferentiableAt ℂ (fderiv ℂ (chartProduct q g)) p := by
    filter_upwards [(prod g).eventually_nhds] with p hp
    exact ⟨hp.self_of_nhds,differentiableAt_jacobian hp⟩
  exact ⟨⟨q,hs,hz,ar,reg⟩,d,dq,di,add⟩

end ComplexFiberBundle.Algebra.LieGroups
end
