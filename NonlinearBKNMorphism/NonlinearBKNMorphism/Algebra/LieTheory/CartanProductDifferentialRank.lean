import NonlinearBKNMorphism.Algebra.LieTheory.CartanAdjointWeightFlow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/- Li–Sheng, arXiv 2602.13838v3, §5, proof of Proposition 5.28,
line 2219. This is the differential calculation for the Cartan
coordinates used in the deformation retraction of G/K onto L/K.

We use the exponential coordinates of CartanAdjointWeightFlow. The
model E is the complex tangent space at the identity. Compactness
suffices for this calculation, so the result applies in particular
to the connected reductive groups in the paper.

Differentiating the one-parameter multiplication law in the transverse
variable and integrating in time gives the exponential derivative.
The imported real weight decomposition supplies the invariant Hermitian
form and its spectral-theorem consequence. The paired invariant
subspace below implements the even and odd parts of the integral. -/

noncomputable section

namespace NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank

open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open Filter Set
open scoped Topology BigOperators

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  (c : ExpChart G E)

private lemma logOne : c.exp.symm (1 : G) = 0 := by
  simpa only [c.exp_zero] using c.exp.left_inv c.zero_mem

private lemma oneTarget : (1 : G) ∈ c.exp.target := by
  simpa only [c.exp_zero] using c.exp.map_source c.zero_mem

private lemma expMinus (x : E) : c.exp (-x) = (c.exp x)⁻¹ := by
  have h : c.exp x * c.exp (-x) = 1 := by
    simpa only [add_neg_cancel, zero_smul, neg_smul, one_smul, c.exp_zero]
      using (c.exp_add x 1 (-1)).symm
  apply mul_left_cancel (a := c.exp x)
  rw [h, mul_inv_cancel]

private lemma expNat (x : E) (n : ℕ) :
    c.exp ((n : ℝ) • x) = (c.exp x) ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_smul, c.exp_zero, pow_zero]
  | succ n ih => rw [Nat.cast_succ, c.exp_add, ih, one_smul, pow_succ]

private lemma reciprocal :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp h

private lemma scaleDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) : HasDerivAt (fun t : ℝ => t • v) v 0 := by
  simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v

private lemma adjOne (v : E) : c.Ad 1 v = v := by
  have h : HasFDerivAt (c.conjugation 1) (ContinuousLinearMap.id ℂ E) 0 := by
    refine (hasFDerivAt_id (𝕜 := ℂ) (0 : E)).congr_of_eventuallyEq ?_
    filter_upwards [c.exp.open_source.mem_nhds c.zero_mem] with x hx
    simp only [ExpChart.conjugation, one_mul, inv_one, mul_one,
      c.exp.left_inv hx, id_eq]
  exact congrArg (fun T : E →L[ℂ] E => T v) h.fderiv

/-- The two partial derivatives of translated chart multiplication. -/
private lemma chartDeriv (g : G) (u v : E) :
    fderiv ℂ (chartProduct c.exp g) 0 (u, v) = c.Ad g u + v := by
  let D := fderiv ℂ (chartProduct c.exp g) (0 : E × E)
  let i := ContinuousLinearMap.inl ℂ E E
  let j := ContinuousLinearMap.inr ℂ E E
  have hd : HasFDerivAt (chartProduct c.exp g) D 0 :=
    (c.mul_chart g).self_of_nhds.1.hasFDerivAt
  have hi : HasFDerivAt (chartProduct c.exp g) D (i 0) := by
    rw [map_zero]
    exact hd
  have hj : HasFDerivAt (chartProduct c.exp g) D (j 0) := by
    rw [map_zero]
    exact hd
  have h₁ : HasFDerivAt (c.conjugation g) (D.comp i) 0 := by
    refine (hi.comp (0 : E) i.hasFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards with x
    change c.exp.symm (g * c.exp x * g⁻¹) =
      c.exp.symm (g * c.exp x * g⁻¹ * c.exp 0)
    rw [c.exp_zero, mul_one]
  have h₂ : HasFDerivAt (fun x : E => x) (D.comp j) (0 : E) := by
    refine (hj.comp (0 : E) j.hasFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [c.exp.open_source.mem_nhds c.zero_mem] with x hx
    change x = c.exp.symm (g * c.exp 0 * g⁻¹ * c.exp x)
    rw [c.exp_zero, mul_one, mul_inv_cancel, one_mul, c.exp.left_inv hx]
  have e₁ : c.Ad g = D.comp i := h₁.fderiv
  have e₂ : D.comp j = ContinuousLinearMap.id ℂ E :=
    h₂.unique (hasFDerivAt_id (𝕜 := ℂ) (0 : E))
  have e : (u, v) = i u + j v := by
    change (u, v) = (u + 0, 0 + v)
    rw [add_zero, zero_add]
  change D (u, v) = c.Ad g u + v
  rw [e, map_add, e₁]
  exact congrArg (fun T : E →L[ℂ] E => D (i u) + T v) e₂

private def logAt (a b : G) : E := c.exp.symm (a⁻¹ * b)

private lemma nearTarget {V : Type*} [TopologicalSpace V] [Zero V]
    {f : V → G} {a : G} (h₀ : f 0 = a) (hf : ContinuousAt f 0) :
    ∀ᶠ u in 𝓝 (0 : V), a⁻¹ * f u ∈ c.exp.target := by
  have ht : Tendsto (fun u => a⁻¹ * f u) (𝓝 (0 : V)) (𝓝 1) := by
    have h : ContinuousAt (fun u => a⁻¹ * f u) (0 : V) :=
      continuousAt_const.mul hf
    simpa only [h₀, inv_mul_cancel] using h.tendsto
  exact ht.eventually (c.exp.open_target.mem_nhds (oneTarget c))

/-- Product rule in left-translated exponential coordinates. -/
private lemma productRule {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : G) (f g : V → G) (ha : f 0 = a) (hb : g 0 = b)
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (df : DifferentiableAt ℝ (fun u => logAt c a (f u)) 0)
    (dg : DifferentiableAt ℝ (fun u => logAt c b (g u)) 0) :
    DifferentiableAt ℝ (fun u => logAt c (a * b) (f u * g u)) 0 ∧
    ∀ v : V, fderiv ℝ (fun u => logAt c (a * b) (f u * g u)) 0 v =
      c.Ad (b⁻¹) (fderiv ℝ (fun u => logAt c a (f u)) 0 v) +
      fderiv ℝ (fun u => logAt c b (g u)) 0 v := by
  let F := fun u => logAt c a (f u)
  let H := fun u => logAt c b (g u)
  let p := fun u => (F u, H u)
  let D := fderiv ℂ (chartProduct c.exp (b⁻¹)) (0 : E × E)
  let M := (fderiv ℝ F 0).prod (fderiv ℝ H 0)
  have hp₀ : p 0 = 0 := by
    change (logAt c a (f 0), logAt c b (g 0)) = ((0 : E), (0 : E))
    simp only [logAt, ha, hb, inv_mul_cancel, logOne]
  have hp : HasFDerivAt p M (0 : V) :=
    df.hasFDerivAt.prodMk dg.hasFDerivAt
  have hd : HasFDerivAt (chartProduct c.exp (b⁻¹)) (D.restrictScalars ℝ)
      (p 0) := by
    rw [hp₀]
    exact (c.mul_chart (b⁻¹)).self_of_nhds.1.hasFDerivAt.restrictScalars ℝ
  have h : HasFDerivAt (fun u => logAt c (a * b) (f u * g u))
      ((D.restrictScalars ℝ).comp M) (0 : V) := by
    refine (hd.comp (0 : V) hp).congr_of_eventuallyEq ?_
    filter_upwards [nearTarget c ha hf, nearTarget c hb hg] with u hu hv
    change c.exp.symm ((a * b)⁻¹ * (f u * g u)) =
      c.exp.symm (b⁻¹ * c.exp (c.exp.symm (a⁻¹ * f u)) * (b⁻¹)⁻¹ *
        c.exp (c.exp.symm (b⁻¹ * g u)))
    rw [c.exp.right_inv hu, c.exp.right_inv hv]
    apply congrArg (fun z : G => c.exp.symm z)
    group
  refine ⟨h.differentiableAt, fun v => ?_⟩
  rw [h.fderiv]
  exact chartDeriv c (b⁻¹) (fderiv ℝ F 0 v) (fderiv ℝ H 0 v)

/- Vary the generator A in exp(tA). The derivative Q(t) is left-translated
back to the identity. Its existence at arbitrary times follows from the
local chart and subdivision of the exponential line. -/

private def expLine (A : E) (t : ℝ) (u : E) : G := c.exp (t • (A + u))

private def logLine (A : E) (t : ℝ) (u : E) : E :=
  logAt c (c.exp (t • A)) (expLine c A t u)

private def Q (A : E) (t : ℝ) : E →L[ℝ] E := fderiv ℝ (logLine c A t) 0

private def regular (A : E) (t : ℝ) : Prop :=
  ContinuousAt (expLine c A t) 0 ∧ DifferentiableAt ℝ (logLine c A t) 0

private def centre (A : E) (t : ℝ) : E × E := (-(t • A), t • A)

private lemma centreZero (A : E) : centre A 0 = 0 := by
  change (-((0 : ℝ) • A), (0 : ℝ) • A) = ((0 : E), (0 : E))
  rw [zero_smul, neg_zero]

private lemma localLine (A : E) :
    ∀ᶠ t : ℝ in 𝓝 0, regular c A t ∧
      ∀ v : E, Q c A t v =
        t • fderiv ℂ (chartProduct c.exp 1) (centre A t) (0, v) := by
  have ht : Continuous (fun t : ℝ => t • A) := continuous_id.smul continuous_const
  have ht₀ : Tendsto (fun t : ℝ => t • A) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using ht.tendsto 0
  have hc : Continuous (centre A) := ht.neg.prodMk ht
  have hc₀ : Tendsto (centre A) (𝓝 0) (𝓝 0) := by
    simpa only [centreZero] using hc.tendsto 0
  filter_upwards [ht₀.eventually (c.exp.open_source.mem_nhds c.zero_mem),
    hc₀.eventually (c.mul_chart 1)] with t hm hd
  let m : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E
  let p : E → E × E := fun u => (-(t • A), t • (A + u))
  let D := fderiv ℂ (chartProduct c.exp 1) (centre A t)
  have hi : HasFDerivAt (fun u : E => t • (A + u)) m (0 : E) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : E)).const_add A).const_smul t
  have hk : HasFDerivAt (fun _ : E => -(t • A)) (0 : E →L[ℝ] E) 0 :=
    hasFDerivAt_const (𝕜 := ℝ) _ _
  have hp : HasFDerivAt p ((0 : E →L[ℝ] E).prod m) 0 := hk.prodMk hi
  have hp₀ : p 0 = centre A t := by simp only [p, centre, add_zero]
  have ho : HasFDerivAt (chartProduct c.exp 1) (D.restrictScalars ℝ) (p 0) := by
    rw [hp₀]
    exact hd.1.hasFDerivAt.restrictScalars ℝ
  have he : logLine c A t = chartProduct c.exp 1 ∘ p := by
    funext u
    simp only [logLine, logAt, expLine, chartProduct, p, Function.comp_apply,
      expMinus, inv_one, one_mul, mul_one]
  have h : HasFDerivAt (logLine c A t)
      ((D.restrictScalars ℝ).comp ((0 : E →L[ℝ] E).prod m)) 0 := by
    rw [he]
    exact ho.comp (0 : E) hp
  refine ⟨⟨?_, h.differentiableAt⟩, ?_⟩
  · have h₀ : ContinuousAt c.exp (t • (A + (0 : E))) := by
      rw [add_zero]
      exact c.exp.continuousAt hm
    have hcomp := h₀.tendsto.comp hi.continuousAt.tendsto
    exact hcomp
  · intro v
    unfold Q
    rw [h.fderiv]
    change D.restrictScalars ℝ ((0 : E), t • v) = t • D (0, v)
    have e : ((0 : E), t • v) = t • ((0 : E), v) := by
      change ((0 : E), t • v) = (t • (0 : E), t • v)
      rw [smul_zero]
    rw [e]
    exact map_smul (D.restrictScalars ℝ) t ((0 : E), v)

private lemma joinLine (A : E) (s t : ℝ)
    (hs : regular c A s) (ht : regular c A t) :
    regular c A (s + t) ∧
      ∀ v : E, Q c A (s + t) v =
        c.Ad ((c.exp (t • A))⁻¹) (Q c A s v) + Q c A t v := by
  have h := productRule c (c.exp (s • A)) (c.exp (t • A))
    (expLine c A s) (expLine c A t)
    (by simp only [expLine, add_zero]) (by simp only [expLine, add_zero])
    hs.1 ht.1 hs.2 ht.2
  have he : expLine c A (s + t) =
      fun u => expLine c A s u * expLine c A t u :=
    funext fun u => c.exp_add (A + u) s t
  unfold regular Q logLine
  rw [he, c.exp_add A s t]
  exact ⟨⟨hs.1.mul ht.1, h.1⟩, h.2⟩

private lemma regularAll (A : E) (t : ℝ) : regular c A t := by
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, regular c A s :=
    (localLine c A).mono fun _ h => h.1
  have ht : Tendsto (fun n : ℕ => t / (n : ℝ)) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
    simpa only [div_eq_mul_inv, mul_zero] using hc.mul reciprocal
  obtain ⟨n, hn, hr⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (ht.eventually hsmall)).exists
  let r := t / (n : ℝ)
  have hstep : regular c A r := hr
  have hm (m : ℕ) : regular c A ((m : ℝ) * r) := by
    induction m with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact hsmall.self_of_nhds
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (joinLine c A _ _ ih hstep).1
  have he : (n : ℝ) * r = t := by
    dsimp [r]
    rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  rw [← he]
  exact hm n

private lemma expContinuous : Continuous c.exp := by
  rw [continuous_iff_continuousAt]
  intro x
  have h : ContinuousAt (expLine c x 1) (x - x) := by
    rw [sub_self]
    exact (regularAll c x 1).1
  have k : ContinuousAt (fun u : E => u - x) x :=
    continuousAt_id.sub continuousAt_const
  have he : expLine c x 1 ∘ (fun u : E => u - x) = c.exp := by
    funext u
    change c.exp ((1 : ℝ) • (x + (u - x))) = c.exp u
    rw [one_smul, add_comm x, sub_add_cancel]
  rw [← he]
  have hcomp := h.tendsto.comp k.tendsto
  exact hcomp

private lemma expPath (x : E) : Continuous (fun t : ℝ => c.exp (t • x)) := by
  have h : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
  exact (expContinuous c).comp h

private lemma Qzero (A v : E) : Q c A 0 v = 0 := by
  simpa only [zero_smul] using (localLine c A).self_of_nhds.2 v

private lemma QderivZero (A v : E) :
    HasDerivAt (fun t : ℝ => Q c A t v) v 0 := by
  let f := fun t : ℝ => fderiv ℂ (chartProduct c.exp 1) (centre A t) (0, v)
  let M : ((E × E) →L[ℂ] E) →L[ℂ] E :=
    ContinuousLinearMap.apply ℂ E ((0 : E), v)
  have ht : DifferentiableAt ℝ (fun t : ℝ => t • A) 0 :=
    (scaleDeriv A).differentiableAt
  have hj : DifferentiableAt ℝ (centre A) 0 := ht.neg.prodMk ht
  have hp : DifferentiableAt ℂ (fderiv ℂ (chartProduct c.exp 1)) (centre A 0) := by
    rw [centreZero]
    exact (c.mul_chart 1).self_of_nhds.2
  have df : DifferentiableAt ℝ f 0 :=
    ((M.hasFDerivAt.comp (centre A 0) hp.hasFDerivAt).restrictScalars ℝ).differentiableAt.comp
      (0 : ℝ) hj
  have hf : f 0 = v := by
    change fderiv ℂ (chartProduct c.exp 1) (centre A 0) (0, v) = v
    rw [centreZero, chartDeriv, map_zero, zero_add]
  have h := (hasDerivAt_id' (0 : ℝ)).smul df.hasDerivAt
  simp only [zero_smul, one_smul, zero_add, add_zero, hf] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [localLine c A] with t ht'
  change Q c A t v = t • f t
  exact ht'.2 v

/-- The derivative in time of the transverse exponential derivative. -/
private lemma Qderiv (A v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Q c A s v)
      (c.Ad (c.exp ((-t) • A)) v) t := by
  let shift : ℝ → ℝ := fun s => s - t
  have h₀ : HasDerivAt (fun s : ℝ => Q c A s v) v (shift t) := by
    have e : shift t = 0 := sub_self t
    rw [e]
    exact QderivZero c A v
  have ds : HasDerivAt shift 1 t := (hasDerivAt_id' t).sub_const t
  have hs : HasDerivAt ((fun s : ℝ => Q c A s v) ∘ shift) v t := by
    simpa only [Function.comp_def, one_smul] using h₀.scomp t ds
  let B := (c.Ad ((c.exp (t • A))⁻¹)).restrictScalars ℝ
  have hd := (B.hasFDerivAt.comp_hasDerivAt t hs).add_const (Q c A t v)
  rw [neg_smul, expMinus]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards with s
  have e := (joinLine c A (s - t) t (regularAll c A _) (regularAll c A _)).2 v
  rw [sub_add_cancel] at e
  exact e

private def leftExp (A : E) : E →ₗ[ℝ] E := (Q c A 1).toLinearMap

private lemma leftExpZero (v : E) : leftExp c 0 v = v := by
  have h : HasFDerivAt (logLine c 0 1) (ContinuousLinearMap.id ℝ E) 0 := by
    refine (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).congr_of_eventuallyEq ?_
    filter_upwards [c.exp.open_source.mem_nhds c.zero_mem] with u hu
    simp only [logLine, logAt, expLine, one_smul, c.exp_zero, zero_add,
      inv_one, one_mul, c.exp.left_inv hu, id_eq]
  exact congrArg (fun T : E →L[ℝ] E => T v) h.fderiv

/- The real Lie algebra is defined by actual exponential curves in L.
Closedness turns the velocity of any subgroup curve into an element of
this Lie algebra by taking powers of increments at times 1/n. -/

private lemma subgroupVelocity (L : Subgroup G) (hL : IsCompact (L : Set G))
    (f : ℝ → G) (h₀ : f 0 = 1) (hc : ContinuousAt f 0)
    (hf : ∀ t, f t ∈ L) (v : E)
    (hd : HasDerivAt (fun t : ℝ => c.exp.symm (f t)) v 0) :
    v ∈ c.realLie L := by
  intro s
  have hs : HasDerivAt (fun t : ℝ => s * t) s 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul s
  have hds : HasDerivAt (fun t : ℝ => c.exp.symm (f (s * t))) (s • v) 0 := by
    have h : HasDerivAt (fun t : ℝ => c.exp.symm (f t)) v (s * 0) := by
      rw [mul_zero]
      exact hd
    exact h.scomp (0 : ℝ) hs
  have hn : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨reciprocal, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change (n : ℝ)⁻¹ ≠ 0
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have hlim : Tendsto (fun n : ℕ =>
      (n : ℝ) • c.exp.symm (f (s * (n : ℝ)⁻¹))) atTop (𝓝 (s • v)) := by
    simpa only [Function.comp_def, zero_add, add_zero, mul_zero, h₀,
      logOne, sub_zero, inv_inv] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hds).comp hn
  have ht : Tendsto (fun n : ℕ => s * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun _ : ℕ => s) atTop (𝓝 s) := tendsto_const_nhds
    simpa only [mul_zero] using h.mul reciprocal
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ c.exp.target := by
    apply hc.tendsto.eventually
    apply c.exp.open_target.mem_nhds
    rw [h₀]
    exact oneTarget c
  refine hL.isClosed.mem_of_tendsto (((expContinuous c).tendsto (s • v)).comp hlim) ?_
  filter_upwards [ht.eventually hm] with n hn'
  change c.exp ((n : ℝ) • c.exp.symm (f (s * (n : ℝ)⁻¹))) ∈ L
  rw [expNat, c.exp.right_inv hn']
  exact L.pow_mem (hf _) n

private lemma chartVelocity (g : G) (x y : E) :
    HasDerivAt (fun t : ℝ => chartProduct c.exp g (t • x, t • y))
      (c.Ad g x + y) 0 := by
  have h : HasFDerivAt (chartProduct c.exp g)
      ((fderiv ℂ (chartProduct c.exp g) 0).restrictScalars ℝ)
      ((0 : ℝ) • (x, y)) := by
    rw [zero_smul]
    exact (c.mul_chart g).self_of_nhds.1.hasFDerivAt.restrictScalars ℝ
  rw [← chartDeriv c g x y]
  exact h.comp_hasDerivAt (0 : ℝ) (scaleDeriv (x, y))

/-- Lie(L) as a real submodule of the tangent model E. -/
def compactLie (L : Subgroup G) (hL : IsCompact (L : Set G)) : Submodule ℝ E where
  carrier := c.realLie L
  zero_mem' := by
    intro t
    rw [smul_zero, c.exp_zero]
    exact L.one_mem
  add_mem' := by
    intro x y hx hy
    refine subgroupVelocity c L hL (fun t => c.exp (t • x) * c.exp (t • y))
      (by simp [c.exp_zero]) ((expPath c x).mul (expPath c y)).continuousAt
      (fun t => L.mul_mem (hx t) (hy t)) (x + y) ?_
    simpa only [chartProduct, one_mul, inv_one, mul_one, adjOne] using
      chartVelocity c 1 x y
  smul_mem' := by
    intro r x hx t
    rw [smul_smul]
    exact hx (t * r)

variable (L : Subgroup G) (hL : IsCompact (L : Set G))

/-- Right translation by a⁻¹ identifies precisely the subgroup velocities
at a with compactLie. The forward implication uses exp(tV)a. -/
theorem rightTangent (a : L) (v : E) :
    v ∈ compactLie c L hL ↔
      ∃ γ : ℝ → G, γ 0 = (a : G) ∧ (∀ t, γ t ∈ L) ∧ ContinuousAt γ 0 ∧
        HasDerivAt (fun t : ℝ => c.exp.symm (γ t * (a : G)⁻¹)) v 0 := by
  constructor
  · intro hv
    have h : ∀ t : ℝ, c.exp (t • v) ∈ L := hv
    refine ⟨fun t => c.exp (t • v) * (a : G), ?_,
      fun t => L.mul_mem (h t) a.property,
      (expPath c v).continuousAt.mul continuousAt_const, ?_⟩
    · change c.exp ((0 : ℝ) • v) * (a : G) = (a : G)
      rw [zero_smul, c.exp_zero, one_mul]
    · have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
        simpa only [zero_smul] using (scaleDeriv v).continuousAt.tendsto
      refine (scaleDeriv v).congr_of_eventuallyEq ?_
      filter_upwards [ht.eventually (c.exp.open_source.mem_nhds c.zero_mem)] with t ht'
      change c.exp.symm (c.exp (t • v) * (a : G) * (a : G)⁻¹) = t • v
      rw [mul_assoc, mul_inv_cancel, mul_one, c.exp.left_inv ht']
  · rintro ⟨γ, h₀, hγ, hc, hd⟩
    exact subgroupVelocity c L hL (fun t => γ t * (a : G)⁻¹)
      (by rw [h₀, mul_inv_cancel]) (hc.mul continuousAt_const)
      (fun t => L.mul_mem (hγ t) (L.inv_mem a.property)) v hd

private lemma adjPreserves (g : G) (hg : g ∈ L) (y : E)
    (hy : y ∈ compactLie c L hL) : c.Ad g y ∈ compactLie c L hL := by
  have h : ∀ t : ℝ, c.exp (t • y) ∈ L := hy
  refine subgroupVelocity c L hL (fun t => g * c.exp (t • y) * g⁻¹)
    (by simp [c.exp_zero])
    ((continuousAt_const.mul (expPath c y).continuousAt).mul continuousAt_const)
    (fun t => L.mul_mem (L.mul_mem hg (h t)) (L.inv_mem hg)) (c.Ad g y) ?_
  simpa only [chartProduct, smul_zero, c.exp_zero, mul_one, add_zero] using
    chartVelocity c g y 0

private lemma adPreserves (x y : E) (hx : x ∈ compactLie c L hL)
    (hy : y ∈ compactLie c L hL) : c.ad x y ∈ compactLie c L hL := by
  let F := fun u : E => c.Ad (c.exp u)
  by_cases hd : DifferentiableAt ℂ F 0
  · let M : (E →L[ℂ] E) →L[ℂ] E := ContinuousLinearMap.apply ℂ E y
    have h : HasFDerivAt (fun u : E => F u y) (M.comp (fderiv ℂ F 0)) 0 :=
      M.hasFDerivAt.comp (0 : E) hd.hasFDerivAt
    let line : ℝ → E := fun t => t • x
    have hl : HasDerivAt line x 0 := scaleDeriv x
    have hl₀ : line 0 = 0 := by simp [line]
    have hr : HasFDerivAt (fun u : E => F u y)
        ((M.comp (fderiv ℂ F 0)).restrictScalars ℝ) (line 0) := by
      rw [hl₀]
      exact h.restrictScalars ℝ
    have d := hr.comp_hasDerivAt (0 : ℝ) hl
    change HasDerivAt (fun t : ℝ => c.Ad (c.exp (t • x)) y) (c.ad x y) 0 at d
    have hx' : ∀ t : ℝ, c.exp (t • x) ∈ L := hx
    have hm (t : ℝ) : c.Ad (c.exp (t • x)) y ∈ compactLie c L hL :=
      adjPreserves c L hL _ (hx' t) y hy
    letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    have hcl : IsClosed (compactLie c L hL : Set E) :=
      (compactLie c L hL).isClosed_of_finiteDimensional
    refine hcl.mem_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.mp d) ?_
    filter_upwards with t
    exact (compactLie c L hL).smul_mem _
      ((compactLie c L hL).sub_mem (hm _) (hm _))
  · change (fderiv ℂ F 0 x) y ∈ compactLie c L hL
    rw [fderiv_zero_of_not_differentiableAt hd]
    exact (compactLie c L hL).zero_mem

/-- Multiplication by i as a real linear endomorphism. -/
def mulI : E →ₗ[ℝ] E :=
  (Complex.I • (LinearMap.id : E →ₗ[ℂ] E)).restrictScalars ℝ

def imaginary (W : Submodule ℝ E) : Submodule ℝ E := W.map mulI

private lemma exchange (x : E) (hx : x ∈ compactLie c L hL) :
    (∀ y ∈ compactLie c L hL,
      c.ad (Complex.I • x) y ∈ imaginary (compactLie c L hL)) ∧
    (∀ y ∈ imaginary (compactLie c L hL),
      c.ad (Complex.I • x) y ∈ compactLie c L hL) := by
  have hi (y : E) : c.ad (Complex.I • x) y = Complex.I • c.ad x y := by
    exact congrArg (fun T : E →L[ℂ] E => T y)
      (map_smul (fderiv ℂ (fun u : E => c.Ad (c.exp u)) 0) Complex.I x)
  constructor
  · intro y hy
    exact ⟨c.ad x y, adPreserves c L hL x y hx hy, (hi y).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    change c.ad (Complex.I • x) (Complex.I • y) ∈ compactLie c L hL
    rw [map_smul, hi, smul_smul, Complex.I_mul_I, neg_one_smul]
    exact (compactLie c L hL).neg_mem (adPreserves c L hL x y hx hy)

/- On a real weight r the integral has scalar value primitive r 1.
The zero weight and both signs of a nonzero weight give positive values. -/

private def primitive (r : ℝ) : ℝ → ℝ :=
  if r = 0 then fun t => t else fun t => (Real.exp (-t * r) - 1) / (-r)

private lemma primitiveDeriv (r t : ℝ) :
    HasDerivAt (primitive r) (Real.exp (-t * r)) t := by
  by_cases hr : r = 0
  · subst r
    simpa [primitive] using hasDerivAt_id' t
  · rw [primitive, if_neg hr]
    let u : ℝ → ℝ := fun s => -s * r
    have h₀ : HasDerivAt u (-r) t := by
      have dh := (hasDerivAt_id' t).mul_const (-r)
      rw [one_mul] at dh
      refine dh.congr_of_eventuallyEq ?_
      filter_upwards with s
      change -s * r = s * (-r)
      rw [neg_mul, mul_neg]
    have h₁ := (Real.hasDerivAt_exp (u t)).comp t h₀
    have h₂ := (h₁.sub_const 1).div_const (-r)
    rw [mul_div_assoc, div_self (neg_ne_zero.mpr hr), mul_one] at h₂
    exact h₂

private lemma primitiveZero (r : ℝ) : primitive r 0 = 0 := by
  by_cases hr : r = 0 <;> simp [primitive, hr]

private lemma primitivePos (r : ℝ) : 0 < primitive r 1 := by
  by_cases hr : r = 0
  · simp [primitive, hr]
  rw [primitive, if_neg hr, neg_one_mul]
  rcases lt_or_gt_of_ne (neg_ne_zero.mpr hr) with h | h
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr h)) h
  · exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr h)) h

private lemma weightValue (A v : E) (r : ℝ)
    (hw : ∀ t : ℝ, c.Ad (c.exp (t • A)) v = Real.exp (t * r) • v) :
    leftExp c A v = primitive r 1 • v := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hc : Continuous (fun t : ℝ => Real.exp (-t * r) • v) :=
    (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).smul continuous_const
  have h₁ (t : ℝ) : HasDerivAt (fun s : ℝ => Q c A s v)
      (Real.exp (-t * r) • v) t := by
    rw [← hw (-t)]
    exact Qderiv c A v t
  have h₂ (t : ℝ) : HasDerivAt (fun s : ℝ => primitive r s • v)
      (Real.exp (-t * r) • v) t := (primitiveDeriv r t).smul_const v
  have e₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h₁ t) (hc.intervalIntegrable (0 : ℝ) 1)
  have e₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h₂ t) (hc.intervalIntegrable (0 : ℝ) 1)
  rw [Qzero, sub_zero] at e₁
  rw [primitiveZero, zero_smul, sub_zero] at e₂
  exact e₁.symm.trans e₂

/-- Expand in a common finite set of real weights, allowing zero components. -/
private lemma weightExpansion (D : Module.End ℂ E)
    (hspan : (⨆ r : ℝ, D.eigenspace (r : ℂ)) = ⊤)
    (s : Finset ℝ) (hs : ∀ r : ℝ, D.eigenspace (r : ℂ) ≠ ⊥ → r ∈ s)
    (z : E) : ∃ f : ℝ → E, (∀ r : ℝ, f r ∈ D.eigenspace (r : ℂ)) ∧
      (∑ r ∈ s, f r) = z := by
  classical
  let W : Submodule ℂ E :=
    { carrier := {v | ∃ f : ℝ → E, (∀ r : ℝ, f r ∈ D.eigenspace (r : ℂ)) ∧
          (∑ r ∈ s, f r) = v}
      zero_mem' := by
        refine ⟨fun _ => 0, fun r => (D.eigenspace (r : ℂ)).zero_mem, ?_⟩
        simp
      add_mem' := by
        rintro v w ⟨f, hf, ef⟩ ⟨g, hg, eg⟩
        refine ⟨fun r => f r + g r,
          fun r => (D.eigenspace (r : ℂ)).add_mem (hf r) (hg r), ?_⟩
        rw [Finset.sum_add_distrib, ef, eg]
      smul_mem' := by
        rintro a v ⟨f, hf, ef⟩
        refine ⟨fun r => a • f r,
          fun r => (D.eigenspace (r : ℂ)).smul_mem a (hf r), ?_⟩
        rw [← Finset.smul_sum, ef] }
  have h : (⨆ r : ℝ, D.eigenspace (r : ℂ)) ≤ W := by
    refine iSup_le ?_
    intro r v hv
    by_cases hr : D.eigenspace (r : ℂ) = ⊥
    · rw [hr, Submodule.mem_bot] at hv
      rw [hv]
      exact W.zero_mem
    · refine ⟨fun a => if a = r then v else 0, ?_, ?_⟩
      · intro a
        change (if a = r then v else (0 : E)) ∈ D.eigenspace (a : ℂ)
        by_cases ha : a = r
        · rw [if_pos ha, ha]
          exact hv
        · rw [if_neg ha]
          exact (D.eigenspace (a : ℂ)).zero_mem
      · simp [hs r hr]
  rw [hspan] at h
  exact h (show z ∈ (⊤ : Submodule ℂ E) from trivial)

/-- An invariant real subspace contains every component of a finite sum
of eigenvectors with distinct real eigenvalues lying in that subspace. -/
private lemma isolate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V) (W : Submodule ℝ V)
    (hW : ∀ v ∈ W, T v ∈ W) (s : Finset ℝ) (f : ℝ → V)
    (he : ∀ r ∈ s, T (f r) = r • f r) (hf : (∑ r ∈ s, f r) ∈ W) :
    ∀ r ∈ s, f r ∈ W := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hf
    have hm : (∑ r ∈ s, (r - a) • f r) ∈ W := by
      have h := W.sub_mem (hW _ hf) (W.smul_mem a hf)
      rw [map_add, he a (Finset.mem_insert_self a s), smul_add,
        add_sub_add_left_eq_sub, map_sum, Finset.smul_sum,
        ← Finset.sum_sub_distrib] at h
      have e : (∑ r ∈ s, (r - a) • f r) =
          ∑ r ∈ s, (T (f r) - a • f r) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [sub_smul, he r (Finset.mem_insert.mpr (Or.inr hr))]
      rw [e]
      exact h
    have hd (r : ℝ) (hr : r ∈ s) :
        T ((r - a) • f r) = r • ((r - a) • f r) := by
      rw [map_smul, he r (Finset.mem_insert.mpr (Or.inr hr)), smul_comm (r - a) r]
    have tail (r : ℝ) (hr : r ∈ s) : f r ∈ W := by
      have h := ih (fun b => (b - a) • f b) hd hm r hr
      have hn : r - a ≠ 0 := sub_ne_zero.mpr (fun e => ha (e ▸ hr))
      have k := W.smul_mem (r - a)⁻¹ h
      rwa [inv_smul_smul₀ hn] at k
    intro r hr
    rcases Finset.mem_insert.mp hr with e | h
    · subst r
      have ht : (∑ r ∈ s, f r) ∈ W := W.sum_mem tail
      simpa using W.sub_mem hf ht
    · exact tail r h

private lemma realEigen (D : Module.End ℂ E) (r : ℝ) (v : E)
    (hv : v ∈ D.eigenspace (r : ℂ)) : D v = r • v := by
  rw [Module.End.mem_eigenspace_iff] at hv
  exact hv.trans (IsScalarTower.algebraMap_smul ℂ r v)

/- The two coordinates carry D and -D. Their sum and difference encode
both parity assertions without assuming a direct sum decomposition of E. -/

private def paired (W : Submodule ℝ E) : Submodule ℝ (E × E) where
  carrier := {p | p.1 + p.2 ∈ imaginary W ∧ p.1 - p.2 ∈ W}
  zero_mem' := by
    change (0 : E) + 0 ∈ imaginary W ∧ (0 : E) - 0 ∈ W
    simp
  add_mem' := by
    intro p q hp hq
    change (p.1 + q.1) + (p.2 + q.2) ∈ imaginary W ∧
      (p.1 + q.1) - (p.2 + q.2) ∈ W
    constructor
    · rw [add_add_add_comm]
      exact (imaginary W).add_mem hp.1 hq.1
    · rw [add_sub_add_comm]
      exact W.add_mem hp.2 hq.2
  smul_mem' := by
    intro a p hp
    change a • p.1 + a • p.2 ∈ imaginary W ∧ a • p.1 - a • p.2 ∈ W
    rw [← smul_add, ← smul_sub]
    exact ⟨(imaginary W).smul_mem a hp.1, W.smul_mem a hp.2⟩

private lemma adNegate (A v : E) : c.ad (-A) v = -c.ad A v := by
  exact congrArg (fun T : E →L[ℂ] E => T v)
    (map_neg (fderiv ℂ (fun u : E => c.Ad (c.exp u)) 0) A)

private lemma pairedInvariant (x : E) (hx : x ∈ compactLie c L hL) :
    ∀ p ∈ paired (compactLie c L hL),
      (((c.ad (Complex.I • x)).restrictScalars ℝ).prodMap
        ((c.ad (-(Complex.I • x))).restrictScalars ℝ)) p ∈
          paired (compactLie c L hL) := by
  intro p hp
  have ex := exchange c L hL x hx
  change p.1 + p.2 ∈ imaginary (compactLie c L hL) ∧
    p.1 - p.2 ∈ compactLie c L hL at hp
  have h₁ := ex.1 _ hp.2
  have h₂ := ex.2 _ hp.1
  rw [map_sub] at h₁
  rw [map_add] at h₂
  change c.ad (Complex.I • x) p.1 + c.ad (-(Complex.I • x)) p.2 ∈
      imaginary (compactLie c L hL) ∧
    c.ad (Complex.I • x) p.1 - c.ad (-(Complex.I • x)) p.2 ∈
      compactLie c L hL
  rw [adNegate, ← sub_eq_add_neg, sub_neg_eq_add]
  exact ⟨h₁, h₂⟩

/-- The even part preserves the imaginary subspace and the odd part
lands in the real Lie algebra. Twice the even part is surjective on E
because its eigenvalues are sums of strictly positive integrals. -/
private lemma parityAndPositive (x : E) (hx : x ∈ compactLie c L hL) :
    (∀ y ∈ imaginary (compactLie c L hL),
      leftExp c (Complex.I • x) y + leftExp c (-(Complex.I • x)) y ∈
        imaginary (compactLie c L hL) ∧
      leftExp c (Complex.I • x) y - leftExp c (-(Complex.I • x)) y ∈
        compactLie c L hL) ∧
    Function.Surjective (leftExp c (Complex.I • x) + leftExp c (-(Complex.I • x))) := by
  classical
  let W := compactLie c L hL
  let A := Complex.I • x
  have hA : A ∈ (fun u : E => Complex.I • u) '' c.realLie L := ⟨x, hx, rfl⟩
  have hN : -A ∈ (fun u : E => Complex.I • u) '' c.realLie L :=
    ⟨-x, W.neg_mem hx, smul_neg Complex.I x⟩
  obtain ⟨sp, _, fin, wt⟩ := realWeightDecomposition c L hL A hA
  obtain ⟨spN, _, finN, wtN⟩ := realWeightDecomposition c L hL (-A) hN
  let s : Finset ℝ := fin.toFinset ∪ finN.toFinset
  have dec := weightExpansion (c.ad A) sp s (fun r hr =>
    Finset.mem_union.mpr (Or.inl (fin.mem_toFinset.mpr hr)))
  have decN := weightExpansion (c.ad (-A)) spN s (fun r hr =>
    Finset.mem_union.mpr (Or.inr (finN.mem_toFinset.mpr hr)))
  have w₁ (r : ℝ) (v : E) (hv : v ∈ (c.ad A).eigenspace (r : ℂ)) :
      leftExp c A v = primitive r 1 • v :=
    weightValue c A v r (fun t => wt t r v hv)
  have w₂ (r : ℝ) (v : E) (hv : v ∈ (c.ad (-A)).eigenspace (r : ℂ)) :
      leftExp c (-A) v = primitive r 1 • v :=
    weightValue c (-A) v r (fun t => wtN t r v hv)
  have w₃ (r : ℝ) (v : E) (hv : v ∈ (c.ad A).eigenspace (r : ℂ)) :
      leftExp c (-A) v = primitive (-r) 1 • v := by
    apply weightValue c (-A) v (-r)
    intro t
    rw [smul_neg, ← neg_smul, wt (-t) r v hv, neg_mul, mul_neg]
  change (∀ y ∈ imaginary W, leftExp c A y + leftExp c (-A) y ∈ imaginary W ∧
    leftExp c A y - leftExp c (-A) y ∈ W) ∧
    Function.Surjective (leftExp c A + leftExp c (-A))
  constructor
  · intro y hy
    obtain ⟨f, hf, ef⟩ := dec y
    obtain ⟨g, hg, eg⟩ := decN y
    let p : ℝ → E × E := fun r => (f r, g r)
    let T := ((c.ad A).restrictScalars ℝ).prodMap ((c.ad (-A)).restrictScalars ℝ)
    let S := (leftExp c A).prodMap (leftExp c (-A))
    have ps : (∑ r ∈ s, p r) = (y, y) := by
      apply Prod.ext
      · change (LinearMap.fst ℝ E E) (∑ r ∈ s, p r) = y
        rw [map_sum]
        exact ef
      · change (LinearMap.snd ℝ E E) (∑ r ∈ s, p r) = y
        rw [map_sum]
        exact eg
    have pm : (∑ r ∈ s, p r) ∈ paired W := by
      rw [ps]
      change y + y ∈ imaginary W ∧ y - y ∈ W
      exact ⟨(imaginary W).add_mem hy hy, by rw [sub_self]; exact W.zero_mem⟩
    have pt (r : ℝ) (_ : r ∈ s) : T (p r) = r • p r := by
      change (c.ad A (f r), c.ad (-A) (g r)) = (r • f r, r • g r)
      rw [realEigen _ _ _ (hf r), realEigen _ _ _ (hg r)]
    have pieces := isolate T (paired W) (pairedInvariant c L hL x hx) s p pt pm
    change S (y, y) ∈ paired W
    rw [← ps, map_sum]
    refine (paired W).sum_mem ?_
    intro r hr
    have e : S (p r) = primitive r 1 • p r := by
      change (leftExp c A (f r), leftExp c (-A) (g r)) =
        (primitive r 1 • f r, primitive r 1 • g r)
      rw [w₁ r _ (hf r), w₂ r _ (hg r)]
    rw [e]
    exact (paired W).smul_mem _ (pieces r hr)
  · intro z
    obtain ⟨f, hf, ef⟩ := dec z
    let b := fun r : ℝ => primitive r 1 + primitive (-r) 1
    refine ⟨∑ r ∈ s, (b r)⁻¹ • f r, ?_⟩
    rw [map_sum, ← ef]
    apply Finset.sum_congr rfl
    intro r _
    have hb : b r ≠ 0 := (add_pos (primitivePos r) (primitivePos (-r))).ne'
    rw [map_smul, LinearMap.add_apply, w₁ r _ (hf r), w₃ r _ (hf r), ← add_smul]
    exact inv_smul_smul₀ hb (f r)

/-- Restrict the invertible even part to its invariant finite-dimensional
subspace, then absorb the odd part in the second tangent variable. -/
private lemma rangeFromParity (W : Submodule ℝ E) (T U : E →ₗ[ℝ] E)
    (hp : ∀ v ∈ imaginary W, T v + U v ∈ imaginary W ∧ T v - U v ∈ W)
    (hs : Function.Surjective (T + U)) (f : W × W →ₗ[ℝ] E)
    (hf : ∀ y a : W, f (y, a) = T (Complex.I • (y : E)) + (a : E)) :
    LinearMap.range f = W ⊔ imaginary W := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  apply le_antisymm
  · rintro _ ⟨⟨y, a⟩, rfl⟩
    rw [hf]
    let v := Complex.I • (y : E)
    have hv : v ∈ imaginary W := ⟨(y : E), y.property, rfl⟩
    have h := hp v hv
    have l : W ≤ W ⊔ imaginary W := le_sup_left
    have r : imaginary W ≤ W ⊔ imaginary W := le_sup_right
    have h₂ : (2 : ℝ) • T v ∈ W ⊔ imaginary W := by
      rw [two_smul]
      have e : T v + T v = (T v + U v) + (T v - U v) := by abel
      rw [e]
      exact (W ⊔ imaginary W).add_mem (r h.1) (l h.2)
    have ht := (W ⊔ imaginary W).smul_mem (2 : ℝ)⁻¹ h₂
    rw [inv_smul_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0)] at ht
    exact (W ⊔ imaginary W).add_mem ht (l a.property)
  · have hw : W ≤ LinearMap.range f := by
      intro v hv
      refine ⟨(0, ⟨v, hv⟩), ?_⟩
      rw [hf]
      change T (Complex.I • (0 : E)) + v = v
      rw [smul_zero, map_zero, zero_add]
    refine sup_le hw ?_
    intro z hz
    have hi : Function.Injective (T + U) := by
      rw [LinearMap.injective_iff_surjective]
      exact hs
    let B : imaginary W →ₗ[ℝ] imaginary W :=
      ((T + U).comp (imaginary W).subtype).codRestrict (imaginary W)
        (fun v => (hp v v.property).1)
    have hb : Function.Surjective B := by
      rw [← LinearMap.injective_iff_surjective]
      intro v w h
      apply Subtype.ext
      apply hi
      exact congrArg (fun u : imaginary W => (u : E)) h
    obtain ⟨v, hv⟩ := hb ⟨z, hz⟩
    have ez : T (v : E) + U (v : E) = z :=
      congrArg (fun u : imaginary W => (u : E)) hv
    have ht : T (v : E) ∈ LinearMap.range f := by
      obtain ⟨y, hy, ey⟩ := v.property
      refine ⟨(⟨y, hy⟩, 0), ?_⟩
      rw [hf]
      change T (mulI y) + (0 : E) = T (v : E)
      rw [ey, add_zero]
    have ho := hw (hp _ v.property).2
    have h := (LinearMap.range f).sub_mem ((LinearMap.range f).add_mem ht ht) ho
    have e : T (v : E) + T (v : E) - (T (v : E) - U (v : E)) =
        T (v : E) + U (v : E) := by abel
    rw [e, ez] at h
    exact h

/-- The exponential of a real subgroup Lie algebra element belongs to L. -/
def expIn (u : compactLie c L hL) : L :=
  ⟨c.exp (u : E), by
    have h : ∀ t : ℝ, c.exp (t • (u : E)) ∈ L := u.property
    simpa only [one_smul] using h 1⟩

/-- The Cartan multiplication map F(X,a) = exp(iX)a. -/
def cartan (p : compactLie c L hL × L) : G :=
  c.exp (Complex.I • (p.1 : E)) * (p.2 : G)

/-- The second-factor tangent representative is exp(B)a. In the target
multiply first on the right by a⁻¹, then on the left by exp(-iX), and use
the identity logarithm. -/
def transported (X : compactLie c L hL) (a : L)
    (p : compactLie c L hL × compactLie c L hL) : E :=
  c.exp.symm (c.exp (-(Complex.I • (X : E))) *
    (cartan c L hL (X + p.1, expIn c L hL p.2 * a) * (a : G)⁻¹))

/-- The real differential in these tangent coordinates. -/
def differential (X : compactLie c L hL) (a : L) :
    compactLie c L hL × compactLie c L hL →ₗ[ℝ] E :=
  (fderiv ℝ (transported c L hL X a) 0).toLinearMap

private lemma differentialFormula (X : compactLie c L hL) (a : L) :
    DifferentiableAt ℝ (transported c L hL X a) 0 ∧
    ∀ Y B : compactLie c L hL, differential c L hL X a (Y, B) =
      leftExp c (Complex.I • (X : E)) (Complex.I • (Y : E)) + (B : E) := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let W := compactLie c L hL
  let A := Complex.I • (X : E)
  let i : W × W →L[ℝ] E :=
    ((mulI (E := E)).comp (W.subtype.comp (LinearMap.fst ℝ W W))).toContinuousLinearMap
  let j : W × W →L[ℝ] E :=
    (W.subtype.comp (LinearMap.snd ℝ W W)).toContinuousLinearMap
  let f : W × W → G := expLine c A 1 ∘ i
  let g : W × W → G := fun p => c.exp (j p)
  have hs := regularAll c A 1
  have f₀ : f 0 = c.exp A := by
    simp only [f, Function.comp_apply, expLine, map_zero, add_zero, one_smul]
  have g₀ : g 0 = 1 := by simp only [g, map_zero, c.exp_zero]
  have hf : ContinuousAt f 0 := by
    have h : ContinuousAt (expLine c A 1) (i 0) := by
      rw [map_zero]
      exact hs.1
    exact h.comp i.continuous.continuousAt
  have hg : ContinuousAt g 0 := ((expContinuous c).comp j.continuous).continuousAt
  have d₀ : HasFDerivAt (logLine c A 1) (Q c A 1) (i 0) := by
    rw [map_zero]
    exact hs.2.hasFDerivAt
  have df : HasFDerivAt (fun p => logAt c (c.exp A) (f p))
      ((Q c A 1).comp i) (0 : W × W) := by
    simpa only [logLine, one_smul, Function.comp_def, f] using
      d₀.comp (0 : W × W) i.hasFDerivAt
  have dg : HasFDerivAt (fun p => logAt c 1 (g p)) j (0 : W × W) := by
    have hj : Tendsto j (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using j.continuous.tendsto (0 : W × W)
    refine j.hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [hj.eventually (c.exp.open_source.mem_nhds c.zero_mem)] with p hp
    simp only [logAt, g, inv_one, one_mul, c.exp.left_inv hp]
  have h := productRule c (c.exp A) 1 f g f₀ g₀ hf hg
    df.differentiableAt dg.differentiableAt
  have he : transported c L hL X a =
      fun p : W × W => logAt c (c.exp A * 1) (f p * g p) := by
    funext p
    change c.exp.symm (c.exp (-A) *
      ((c.exp (Complex.I • ((X : E) + (p.1 : E))) * (c.exp (p.2 : E) * (a : G))) *
        (a : G)⁻¹)) =
      c.exp.symm ((c.exp A * 1)⁻¹ *
        (c.exp ((1 : ℝ) • (A + Complex.I • (p.1 : E))) * c.exp (p.2 : E)))
    simp only [A, expMinus, smul_add, one_smul, mul_one, mul_assoc, mul_inv_cancel]
  unfold differential
  rw [he]
  refine ⟨h.1, fun Y B => ?_⟩
  change fderiv ℝ (fun p : W × W => logAt c (c.exp A * 1) (f p * g p))
    0 (Y, B) = _
  rw [h.2 (Y, B), inv_one, adjOne, df.fderiv, dg.fderiv]
  rfl

/-- The coordinate differential computes the velocity for arbitrary
subgroup curves with the prescribed right-translated tangent vector.
Together with rightTangent this identifies the full second tangent space. -/
theorem differentialOnCurves (X Y : compactLie c L hL) (a : L)
    (ξ : ℝ → compactLie c L hL) (γ : ℝ → L) (v : E)
    (hξ : ξ 0 = X) (dξ : HasDerivAt ξ Y 0)
    (hγ : γ 0 = a) (hc : ContinuousAt (fun t => (γ t : G)) 0)
    (dγ : HasDerivAt (fun t => c.exp.symm ((γ t : G) * (a : G)⁻¹)) v 0) :
    ∃ hv : v ∈ compactLie c L hL,
      HasDerivAt (fun t => c.exp.symm (c.exp (-(Complex.I • (X : E))) *
        (cartan c L hL (ξ t, γ t) * (a : G)⁻¹)))
        (differential c L hL X a (Y, ⟨v, hv⟩)) 0 := by
  have hv : v ∈ compactLie c L hL :=
    (rightTangent c L hL a v).mpr
      ⟨fun t => (γ t : G), congrArg (fun b : L => (b : G)) hγ,
        fun t => (γ t).property, hc, dγ⟩
  refine ⟨hv, ?_⟩
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let W := compactLie c L hL
  let A := Complex.I • (X : E)
  let i : W →L[ℝ] E := ((mulI (E := E)).comp W.subtype).toContinuousLinearMap
  let u : ℝ → E := fun t => i (ξ t - X)
  have du : HasDerivAt u (i Y) 0 := by
    have k := i.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (dξ.sub_const X)
    exact k
  have u₀ : u 0 = 0 := by simp only [u, hξ, sub_self, map_zero]
  let f : ℝ → G := expLine c A 1 ∘ u
  let g : ℝ → G := fun t => (γ t : G) * (a : G)⁻¹
  have hs := regularAll c A 1
  have f₀ : f 0 = c.exp A := by
    simp only [f, Function.comp_apply, u₀, expLine, add_zero, one_smul]
  have g₀ : g 0 = 1 := by simp only [g, hγ, mul_inv_cancel]
  have hf : ContinuousAt f 0 := by
    have he : ContinuousAt (expLine c A 1) (u 0) := by
      rw [u₀]
      exact hs.1
    exact he.comp du.continuousAt
  have hg : ContinuousAt g 0 := hc.mul continuousAt_const
  have d₀ : HasFDerivAt (logLine c A 1) (Q c A 1) (u 0) := by
    rw [u₀]
    exact hs.2.hasFDerivAt
  have df : HasDerivAt (fun t => logAt c (c.exp A) (f t)) (Q c A 1 (i Y)) 0 := by
    have k := d₀.comp_hasDerivAt (0 : ℝ) du
    change HasDerivAt (fun t : ℝ => logAt c (c.exp ((1 : ℝ) • A)) (f t))
      (Q c A 1 (i Y)) 0 at k
    rw [one_smul] at k
    exact k
  have dg : HasDerivAt (fun t => logAt c 1 (g t)) v 0 := by
    simp only [logAt, inv_one, one_mul]
    exact dγ
  have h := productRule c (c.exp A) 1 f g f₀ g₀ hf hg
    df.differentiableAt dg.differentiableAt
  have e := h.2 (1 : ℝ)
  rw [inv_one, adjOne] at e
  change deriv (fun t => logAt c (c.exp A * 1) (f t * g t)) 0 =
    deriv (fun t => logAt c (c.exp A) (f t)) 0 +
    deriv (fun t => logAt c 1 (g t)) 0 at e
  rw [df.deriv, dg.deriv] at e
  have k : HasDerivAt (fun t => logAt c (c.exp A * 1) (f t * g t))
      (differential c L hL X a (Y, ⟨v, hv⟩)) 0 := by
    have hd := h.1.hasDerivAt
    rw [e] at hd
    rw [(differentialFormula c L hL X a).2 Y ⟨v, hv⟩]
    exact hd
  refine k.congr_of_eventuallyEq ?_
  filter_upwards with t
  have eu : A + u t = Complex.I • (ξ t : E) := by
    change Complex.I • (X : E) + Complex.I • ((ξ t : E) - (X : E)) = _
    rw [← smul_add, add_comm (X : E), sub_add_cancel]
  change c.exp.symm (c.exp (-A) *
      ((c.exp (Complex.I • (ξ t : E)) * (γ t : G)) * (a : G)⁻¹)) =
    c.exp.symm ((c.exp A * 1)⁻¹ *
      (c.exp ((1 : ℝ) • (A + u t)) * ((γ t : G) * (a : G)⁻¹)))
  rw [expMinus, mul_one, one_smul, eu, mul_assoc]

/-- The transported image is exactly Lie(L) + i Lie(L) at every point.
Its real dimension is independent of the point, and at (0,1) the
differential sends (Y,B) to iY+B. Maximal compactness is expressed
in the subgroup order. The proof needs no reductivity hypothesis,
which gives the asserted result for connected complex reductive G. -/
theorem transportedRange [ConnectedSpace G]
    (_maximal : ∀ K : Subgroup G, L ≤ K → IsCompact (K : Set G) → K = L) :
    (∀ (X : compactLie c L hL) (a : L),
      DifferentiableAt ℝ (transported c L hL X a) 0 ∧
      LinearMap.range (differential c L hL X a) =
        compactLie c L hL ⊔ imaginary (compactLie c L hL) ∧
      Module.finrank ℝ (LinearMap.range (differential c L hL X a)) =
        Module.finrank ℝ ↥(compactLie c L hL ⊔ imaginary (compactLie c L hL))) ∧
    ∀ Y B : compactLie c L hL,
      differential c L hL 0 1 (Y, B) = Complex.I • (Y : E) + (B : E) := by
  constructor
  · intro X a
    obtain ⟨hd, hf⟩ := differentialFormula c L hL X a
    obtain ⟨hp, hs⟩ := parityAndPositive c L hL (X : E) X.property
    have hr := rangeFromParity (compactLie c L hL)
      (leftExp c (Complex.I • (X : E))) (leftExp c (-(Complex.I • (X : E))))
      hp hs (differential c L hL X a) hf
    exact ⟨hd, hr, by rw [hr]⟩
  · intro Y B
    have h := (differentialFormula c L hL 0 1).2 Y B
    change differential c L hL 0 1 (Y, B) =
      leftExp c (Complex.I • (0 : E)) (Complex.I • (Y : E)) + (B : E) at h
    rw [smul_zero, leftExpZero] at h
    exact h

end NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank

end