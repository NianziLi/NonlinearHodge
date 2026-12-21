import NonlinearBKNMorphism.Algebra.LieTheory.ReductiveRayCentralizerDirection
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-! Exponential coordinates for the symmetric space in the proof of
Theorem 5.16 of G-harmonic metrics and Higgs bundles. We use the exponential
chart of the centralizing-direction theorem, including its global
one-parameter law. -/

noncomputable section
open Filter Topology
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow

namespace ComplexFiberBundle.Analysis.HarmonicMaps.Cartan

variable {G : Type*} {E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] (c : ExpChart G E)

theorem logOne : c.exp.symm (1 : G) = 0 := by
  simpa only [c.exp_zero] using c.exp.left_inv c.zero_mem

theorem oneTarget : (1 : G) ∈ c.exp.target := by
  simpa only [c.exp_zero] using c.exp.map_source c.zero_mem

theorem logNear : Tendsto c.exp.symm (𝓝 (1 : G)) (𝓝 (0 : E)) := by
  simpa only [logOne c] using (c.exp.symm.continuousAt (oneTarget c)).tendsto

theorem expMinus (x : E) : c.exp (-x) = (c.exp x)⁻¹ := by
  have h : c.exp x * c.exp (-x) = 1 := by
    simpa only [add_neg_cancel, zero_smul, neg_smul, one_smul, c.exp_zero]
      using (c.exp_add x 1 (-1)).symm
  apply mul_left_cancel (a := c.exp x)
  rw [h, mul_inv_cancel]

theorem expNat (x : E) (n : ℕ) : c.exp ((n : ℝ) • x) = (c.exp x) ^ n := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_smul, c.exp_zero, pow_zero]
  | succ n ih => rw [Nat.cast_succ, c.exp_add, ih, one_smul, pow_succ]

theorem expRoot (x : E) {n : ℕ} (hn : 0 < n) :
    c.exp ((n : ℝ)⁻¹ • x) ^ n = c.exp x := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← expNat c, smul_smul, mul_inv_cancel₀ hn', one_smul]

theorem recipLim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem recipPunctured : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨recipLim, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact inv_ne_zero (by exact_mod_cast hn.ne')

theorem expContinuous : Continuous (fun x : E => c.exp x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • x) atTop (𝓝 0) := by
    simpa only [zero_smul] using recipLim.smul_const x
  obtain ⟨n, hx, hn⟩ := ((ht.eventually (c.exp.open_source.mem_nhds c.zero_mem)).and
    (eventually_gt_atTop (0 : ℕ))).exists
  have sc : Continuous (fun y : E => (n : ℝ)⁻¹ • y) :=
    continuous_const.smul continuous_id
  have hc : ContinuousAt (fun y : E => c.exp ((n : ℝ)⁻¹ • y)) x :=
    (c.exp.continuousAt hx).comp sc.continuousAt
  have hp : ContinuousAt (fun y : E => c.exp ((n : ℝ)⁻¹ • y) ^ n) x := hc.pow n
  have he : (fun y : E => c.exp ((n : ℝ)⁻¹ • y) ^ n) = fun y => c.exp y :=
    funext fun y => expRoot c y hn
  rwa [he] at hp

theorem expRayZero (x : E) :
    Tendsto (fun t : ℝ => c.exp (t • x)) (𝓝 0) (𝓝 1) := by
  have h : Continuous (fun t : ℝ => c.exp (t • x)) :=
    (expContinuous c).comp (continuous_id.smul continuous_const)
  simpa only [zero_smul, c.exp_zero] using h.tendsto 0

def mulLog (p : E × E) : E := c.exp.symm (c.exp p.1 * c.exp p.2)

theorem mulLogSmooth : ∀ᶠ p in 𝓝 (0 : E × E),
    DifferentiableAt ℂ (mulLog c) p ∧ DifferentiableAt ℂ (fderiv ℂ (mulLog c)) p := by
  have he : chartProduct c.exp (1 : G) = mulLog c := by
    funext p
    simp only [chartProduct, mulLog, one_mul, inv_one, mul_one]
  rw [← he]
  exact c.mul_chart 1

theorem dMulLog : HasFDerivAt (mulLog c)
    (ContinuousLinearMap.fst ℂ E E + ContinuousLinearMap.snd ℂ E E) 0 := by
  let A := fderiv ℂ (mulLog c) 0
  have hd : HasFDerivAt (mulLog c) A 0 := (mulLogSmooth c).self_of_nhds.1.hasFDerivAt
  let i := ContinuousLinearMap.inl ℂ E E
  let j := ContinuousLinearMap.inr ℂ E E
  have hi : A.comp i = ContinuousLinearMap.id ℂ E := by
    have d : HasFDerivAt (mulLog c) A (i 0) := by rw [map_zero]; exact hd
    have e : HasFDerivAt (mulLog c ∘ i) (ContinuousLinearMap.id ℂ E) 0 := by
      refine (ContinuousLinearMap.id ℂ E).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [c.exp.open_source.mem_nhds c.zero_mem] with x hx
      change c.exp.symm (c.exp x * c.exp 0) = x
      rw [c.exp_zero, mul_one, c.exp.left_inv hx]
    exact (d.comp (0 : E) i.hasFDerivAt).unique e
  have hj : A.comp j = ContinuousLinearMap.id ℂ E := by
    have d : HasFDerivAt (mulLog c) A (j 0) := by rw [map_zero]; exact hd
    have e : HasFDerivAt (mulLog c ∘ j) (ContinuousLinearMap.id ℂ E) 0 := by
      refine (ContinuousLinearMap.id ℂ E).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [c.exp.open_source.mem_nhds c.zero_mem] with x hx
      change c.exp.symm (c.exp 0 * c.exp x) = x
      rw [c.exp_zero, one_mul, c.exp.left_inv hx]
    exact (d.comp (0 : E) j.hasFDerivAt).unique e
  have he : A = ContinuousLinearMap.fst ℂ E E + ContinuousLinearMap.snd ℂ E E := by
    apply ContinuousLinearMap.ext
    rintro ⟨x,y⟩
    change A (x,y) = x + y
    have h₁ : A (x,0) = x := DFunLike.congr_fun hi x
    have h₂ : A (0,y) = y := DFunLike.congr_fun hj y
    rw [show (x,y) = (x,0) + (0,y) by simp, map_add, h₁, h₂]
  rwa [he] at hd

theorem rayD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (x : F) :
    HasDerivAt (fun t : ℝ => t • x) x 0 := by
  simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const x

theorem scaledLimit (f : ℝ → E) (z : E) (hf : HasDerivAt f z 0) (h0 : f 0 = 0) :
    Tendsto (fun n : ℕ => (n : ℝ) • f (n : ℝ)⁻¹) atTop (𝓝 z) := by
  have h := (hasDerivAt_iff_tendsto_slope.mp hf).comp recipPunctured
  change Tendsto (fun n : ℕ => ((n : ℝ)⁻¹ - 0)⁻¹ • (f (n : ℝ)⁻¹ - f 0))
    atTop (𝓝 z) at h
  simpa only [sub_zero, h0, inv_inv] using h

theorem productLogLimit (x y : E) :
    Tendsto (fun n : ℕ => (n : ℝ) • mulLog c ((n : ℝ)⁻¹ • x, (n : ℝ)⁻¹ • y))
      atTop (𝓝 (x + y)) := by
  apply scaledLimit (fun t : ℝ => mulLog c (t • x,t • y)) (x+y)
  · have d := (dMulLog c).restrictScalars ℝ
    have h : HasFDerivAt (mulLog c)
        ((ContinuousLinearMap.fst ℂ E E + ContinuousLinearMap.snd ℂ E E).restrictScalars ℝ)
        ((0 : ℝ) • (x,y)) := by rw [zero_smul]; exact d
    exact h.comp_hasDerivAt (0 : ℝ) (rayD (x,y))
  · simp only [mulLog, zero_smul, c.exp_zero, one_mul, logOne c]

theorem powerLimit (u : ℝ → G) (z : E) (hu : Tendsto u (𝓝 0) (𝓝 1))
    (hz : Tendsto (fun n : ℕ => (n : ℝ) • c.exp.symm (u (n : ℝ)⁻¹)) atTop (𝓝 z)) :
    Tendsto (fun n : ℕ => u (n : ℝ)⁻¹ ^ n) atTop (𝓝 (c.exp z)) := by
  refine ((expContinuous c).tendsto z |>.comp hz).congr' ?_
  filter_upwards [(hu.comp recipLim).eventually
    (c.exp.open_target.mem_nhds (oneTarget c))] with n hn
  change c.exp ((n : ℝ) • c.exp.symm (u (n : ℝ)⁻¹)) = u (n : ℝ)⁻¹ ^ n
  change u ((n : ℝ)⁻¹) ∈ c.exp.target at hn
  rw [expNat c, c.exp.right_inv hn]

theorem trotter (x y : E) : Tendsto
    (fun n : ℕ => (c.exp ((n : ℝ)⁻¹ • x) * c.exp ((n : ℝ)⁻¹ • y)) ^ n)
    atTop (𝓝 (c.exp (x+y))) := by
  apply powerLimit c (fun t : ℝ => c.exp (t • x) * c.exp (t • y)) (x+y)
  · simpa only [one_mul] using (expRayZero c x).mul (expRayZero c y)
  · exact productLogLimit c x y

theorem expAddComm (x y : E)
    (h : ∀ t : ℝ, Commute (c.exp (t • x)) (c.exp (t • y))) :
    c.exp (x+y) = c.exp x * c.exp y := by
  apply tendsto_nhds_unique (trotter c x y)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [(h _).mul_pow, expRoot c x hn, expRoot c y hn]

theorem conjPower (g a : G) (n : ℕ) : (g * a * g⁻¹) ^ n = g * a ^ n * g⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, pow_succ]; group

theorem adScale (g : G) (t : ℝ) (x : E) : c.Ad g (t • x) = t • c.Ad g x :=
  ((c.Ad g).restrictScalars ℝ).map_smul t x

theorem expAd (g : G) (x : E) : c.exp (c.Ad g x) = g * c.exp x * g⁻¹ := by
  let i := ContinuousLinearMap.inl ℂ E E
  have h : DifferentiableAt ℂ (chartProduct c.exp g) (i 0) :=
    (c.mul_chart g).self_of_nhds.1
  have d := h.comp (0 : E) i.differentiableAt
  change DifferentiableAt ℂ
    (fun y : E => c.exp.symm (g * c.exp y * g⁻¹ * c.exp 0)) 0 at d
  have e : DifferentiableAt ℂ (c.conjugation g) 0 := by
    change DifferentiableAt ℂ
      (fun y : E => c.exp.symm (g * c.exp y * g⁻¹)) 0
    simpa only [c.exp_zero, mul_one] using d
  let u := fun t : ℝ => g * c.exp (t • x) * g⁻¹
  have hu : Tendsto u (𝓝 0) (𝓝 1) := by
    have a : Tendsto (fun _ : ℝ => g) (𝓝 0) (𝓝 g) := tendsto_const_nhds
    have b : Tendsto (fun _ : ℝ => g⁻¹) (𝓝 0) (𝓝 g⁻¹) := tendsto_const_nhds
    simpa only [u, mul_one, mul_inv_cancel] using (a.mul (expRayZero c x)).mul b
  have df : HasFDerivAt (c.conjugation g) ((c.Ad g).restrictScalars ℝ) ((0 : ℝ) • x) := by
    rw [zero_smul]
    exact e.hasFDerivAt.restrictScalars ℝ
  have dh : HasDerivAt (fun t => c.exp.symm (u t)) (c.Ad g x) 0 := by
    let q : ℝ → E := fun t => t • x
    have dq : HasDerivAt q x 0 := rayD x
    have d₀ : HasFDerivAt (c.conjugation g) ((c.Ad g).restrictScalars ℝ) (q 0) := df
    have dc := d₀.comp_hasDerivAt (0 : ℝ) dq
    exact dc
  have he : c.exp.symm (u 0) = 0 := by
    simp only [u, zero_smul, c.exp_zero, mul_one, mul_inv_cancel, logOne c]
  have ht := powerLimit c u (c.Ad g x) hu (scaledLimit _ _ dh he)
  apply tendsto_nhds_unique ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change g * c.exp x * g⁻¹ = (g * c.exp ((n : ℝ)⁻¹ • x) * g⁻¹) ^ n
  rw [conjPower, expRoot c x hn]

theorem rayUnique {x y : E} (h : ∀ t : ℝ, c.exp (t • x) = c.exp (t • y)) : x = y := by
  have hx : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • x) atTop (𝓝 0) := by
    simpa only [zero_smul] using recipLim.smul_const x
  have hy : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • y) atTop (𝓝 0) := by
    simpa only [zero_smul] using recipLim.smul_const y
  obtain ⟨n,h₁,h₂,hn⟩ := ((hx.eventually (c.exp.open_source.mem_nhds c.zero_mem)).and
    ((hy.eventually (c.exp.open_source.mem_nhds c.zero_mem)).and
      (eventually_gt_atTop (0 : ℕ)))).exists
  have eq := congrArg (fun a : G => (n : ℝ) • c.exp.symm a) (h (n : ℝ)⁻¹)
  have ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa only [c.exp.left_inv h₁, c.exp.left_inv h₂, smul_smul, mul_inv_cancel₀ ne,
    one_smul] using eq

theorem adOne (x : E) : c.Ad 1 x = x := by
  apply rayUnique c
  intro t
  rw [← adScale c, expAd c, one_mul, inv_one, mul_one]

theorem adMul (a b : G) (x : E) : c.Ad (a*b) x = c.Ad a (c.Ad b x) := by
  apply rayUnique c
  intro t
  simp only [← adScale c, expAd c, mul_inv_rev, mul_assoc]

theorem adInjective (g : G) : Function.Injective (c.Ad g) := by
  intro x y e
  have h := congrArg (c.Ad g⁻¹) e
  simpa only [← adMul c, inv_mul_cancel, adOne c] using h

/-- In the local multiplication chart conjugation by exp x is the
composition of the two partial multiplications by x and by -x. -/
theorem adRegular : DifferentiableAt ℂ (fun x : E => c.Ad (c.exp x)) 0 := by
  let i := ContinuousLinearMap.inl ℂ E E
  let j := ContinuousLinearMap.inr ℂ E E
  let D := fderiv ℂ (mulLog c)
  let R : E → E →L[ℂ] E := fun x =>
    ((D (x,-x)).comp j).comp ((D (0,-x)).comp i)
  have d : DifferentiableAt ℂ D 0 := (mulLogSmooth c).self_of_nhds.2
  have p : DifferentiableAt ℂ (fun x : E => (x,-x)) 0 := by fun_prop
  have q : DifferentiableAt ℂ (fun x : E => ((0 : E),-x)) 0 := by fun_prop
  have d₀ : DifferentiableAt ℂ D ((0 : E),-(0 : E)) := by
    rw [neg_zero]
    exact d
  have d₁ : DifferentiableAt ℂ (fun x : E => D (x,-x)) 0 :=
    d₀.comp (0 : E) p
  have d₂ : DifferentiableAt ℂ (fun x : E => D (0,-x)) 0 :=
    d₀.comp (0 : E) q
  have di : DifferentiableAt ℂ (fun _ : E => i) 0 := by fun_prop
  have dj : DifferentiableAt ℂ (fun _ : E => j) 0 := by fun_prop
  have dr : DifferentiableAt ℂ R 0 :=
    (d₁.clm_comp dj).clm_comp (d₂.clm_comp di)
  have zprod : (0 : E × E) = (0,0) := rfl
  have hp : Tendsto (fun x : E => (x,-x)) (𝓝 0) (𝓝 0) := by
    rw [zprod]
    simpa only [neg_zero] using p.continuousAt.tendsto
  have hq : Tendsto (fun x : E => ((0 : E),-x)) (𝓝 0) (𝓝 0) := by
    rw [zprod]
    simpa only [neg_zero] using q.continuousAt.tendsto
  have hn : Tendsto (fun x : E => -x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : E))
  refine dr.congr_of_eventuallyEq ?_
  filter_upwards [hp.eventually (mulLogSmooth c), hq.eventually (mulLogSmooth c),
    hn.eventually (c.exp.open_source.mem_nhds c.zero_mem)] with x h₁ h₂ hx
  let u := fun y : E => mulLog c (y,-x)
  have du : HasFDerivAt (fun y : E => (y,-x)) i 0 :=
    (hasFDerivAt_id (𝕜 := ℂ) (0 : E)).prodMk (hasFDerivAt_const _ _)
  have dv : HasFDerivAt (fun y : E => (x,y)) j (-x) :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id (𝕜 := ℂ) (-x))
  have u0 : u 0 = -x := by
    simp only [u, mulLog, c.exp_zero, one_mul, c.exp.left_inv hx]
  have du' : HasFDerivAt u ((D (0,-x)).comp i) 0 := by
    let a : E → E × E := fun y => (y,-x)
    have da : HasFDerivAt a i 0 := du
    have dm : HasFDerivAt (mulLog c) (D (0,-x)) (a 0) := h₂.1.hasFDerivAt
    have dc := dm.comp (0 : E) da
    exact dc
  have dv' : HasFDerivAt (fun y : E => mulLog c (x,y)) ((D (x,-x)).comp j) (u 0) := by
    rw [u0]
    exact h₁.1.hasFDerivAt.comp (-x) dv
  have hlog : HasFDerivAt (c.conjugation (c.exp x)) (R x) 0 := by
    refine (dv'.comp (0 : E) du').congr_of_eventuallyEq ?_
    have hc : Continuous (fun y : E => c.exp y * c.exp (-x)) :=
      (expContinuous c).mul continuous_const
    have hm : ∀ᶠ y in 𝓝 (0 : E), c.exp y * c.exp (-x) ∈ c.exp.target :=
      (hc.tendsto 0).eventually (c.exp.open_target.mem_nhds (by
        simpa only [c.exp_zero, one_mul] using c.exp.map_source hx))
    filter_upwards [hm] with y hy
    change c.exp.symm (c.exp x * c.exp y * (c.exp x)⁻¹) =
      c.exp.symm (c.exp x * c.exp (c.exp.symm (c.exp y * c.exp (-x))))
    rw [c.exp.right_inv hy, expMinus c, mul_assoc]
  exact hlog.fderiv

theorem adContinuous : Continuous (fun g : G => c.Ad g) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  have hg : Tendsto (fun u : G => u * g⁻¹) (𝓝 g) (𝓝 1) := by
    have a : Continuous (fun u : G => u * g⁻¹) := continuous_id.mul continuous_const
    simpa only [mul_inv_cancel] using a.tendsto g
  let B : (E →L[ℂ] E) → (E →L[ℂ] E) := fun L => L.comp (c.Ad g)
  have hc : Continuous B := continuous_id.clm_comp continuous_const
  have hzero : B (c.Ad (c.exp 0)) = c.Ad g := by
    ext x
    change c.Ad (c.exp 0) (c.Ad g x) = c.Ad g x
    rw [c.exp_zero, adOne c]
  have h := (hc.tendsto (c.Ad (c.exp 0))).comp
    ((adRegular c).continuousAt.tendsto.comp ((logNear c).comp hg))
  rw [hzero] at h
  refine h.congr' ?_
  filter_upwards [hg.eventually (c.exp.open_target.mem_nhds (oneTarget c))] with u hu
  apply ContinuousLinearMap.ext
  intro x
  change c.Ad (c.exp (c.exp.symm (u * g⁻¹))) (c.Ad g x) = c.Ad u x
  rw [c.exp.right_inv hu, ← adMul c, mul_assoc, inv_mul_cancel, mul_one]

theorem adVelocity (x y : E) :
    HasDerivAt (fun t : ℝ => c.Ad (c.exp (t • x)) y) (c.ad x y) 0 := by
  let L : (E →L[ℂ] E) →L[ℂ] E := ContinuousLinearMap.apply ℂ E y
  let D := fderiv ℂ (fun u : E => c.Ad (c.exp u)) 0
  have hd : HasFDerivAt (fun u : E => c.Ad (c.exp u) y) (L.comp D) 0 :=
    L.hasFDerivAt.comp (0 : E) (adRegular c).hasFDerivAt
  have hr : HasFDerivAt (fun u : E => c.Ad (c.exp u) y)
      ((L.comp D).restrictScalars ℝ) ((0 : ℝ) • x) := by
    rw [zero_smul]
    exact hd.restrictScalars ℝ
  exact hr.comp_hasDerivAt (0 : ℝ) (rayD x)

theorem adRayDerivative (x y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => c.Ad (c.exp (s • x)) y)
      (c.ad x (c.Ad (c.exp (t • x)) y)) t := by
  let v := c.Ad (c.exp (t • x)) y
  let q : ℝ → ℝ := fun s => s - t
  have h : HasDerivAt (fun s : ℝ => c.Ad (c.exp (s • x)) v) (c.ad x v) (q t) := by
    unfold q
    rw [sub_self]
    exact adVelocity c x v
  have dq : HasDerivAt q 1 t := (hasDerivAt_id' t).sub_const t
  have d : HasDerivAt ((fun s : ℝ => c.Ad (c.exp (s • x)) v) ∘ q) (c.ad x v) t := by
    simpa only [one_smul] using h.scomp t dq
  refine d.congr_of_eventuallyEq ?_
  filter_upwards with s
  change c.Ad (c.exp (s • x)) y =
    c.Ad (c.exp ((s-t) • x)) (c.Ad (c.exp (t • x)) y)
  rw [← adMul c, ← c.exp_add, sub_add_cancel]

/-- Local left multiplication generates a connected topological group. -/
theorem generate [ConnectedSpace G] (P : G → Prop) (h₁ : P 1)
    (step : ∀ᶠ a in 𝓝 (1 : G), ∀ b, P b → P (a*b)) : ∀ b, P b := by
  let S := {b : G | P b}
  have ho : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro b hb
    have t : Tendsto (fun u : G => u * b⁻¹) (𝓝 b) (𝓝 1) := by
      have f : Continuous (fun u : G => u * b⁻¹) := continuous_id.mul continuous_const
      simpa only [mul_inv_cancel] using f.tendsto b
    change ∀ᶠ u in 𝓝 b, P u
    filter_upwards [t.eventually step] with u hu
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hu b hb
  have hc : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro b hb
    have t : Tendsto (fun u : G => b * u⁻¹) (𝓝 b) (𝓝 1) := by
      have f : Continuous (fun u : G => b * u⁻¹) := continuous_const.mul continuous_inv
      simpa only [mul_inv_cancel] using f.tendsto b
    change ∀ᶠ u in 𝓝 b, ¬ P u
    filter_upwards [t.eventually step] with u hu
    intro hp
    apply hb
    change P b
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hu u hp
  have hcl : IsClopen S := by constructor <;> assumption
  have e : S = Set.univ := hcl.eq_univ ⟨1,h₁⟩
  intro b
  change b ∈ S
  rw [e]
  exact Set.mem_univ b

end ComplexFiberBundle.Analysis.HarmonicMaps.Cartan
end