import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, Lemma 3.23.
Identity coordinates and local matrix calculus. A representation with
injective differential gives coordinates locally, even when its kernel
is nontrivial. In logarithmic coordinates the local image is linear by
the doubling identity. Repeated squaring constructs the exponential.
-/

noncomputable section

open Set Filter NormedSpace
open scoped Topology ContDiff

set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieAlgebras

/-- Normalized identity chart, expressed by its two inverse germs.
Only their values near the indicated base points are used. -/
structure IdentityChart (G E : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] where
  read : G → E
  pt : E → G
  read_one : read 1 = 0
  pt_zero : pt 0 = 1
  toZero : Tendsto read (𝓝 1) (𝓝 0)
  toOne : Tendsto pt (𝓝 0) (𝓝 1)
  read_pt : ∀ᶠ v in 𝓝 0, read (pt v) = v
  pt_read : ∀ᶠ g in 𝓝 1, pt (read g) = g

/-- The complex exponential in identity coordinates. The line through
each tangent vector is a one-parameter homomorphism with that velocity.
The neighborhood assertion records the local generation property. -/
structure IdentityChart.Exponential {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (c : IdentityChart G E)
    (X : E → G) : Prop where
  zero : X 0 = 1
  line : ∀ v : E, ∀ s t : ℂ, X ((s+t) • v) = X (s • v) * X (t • v)
  cont : ContinuousAt X 0
  deriv : HasFDerivAt (fun v => c.read (X v)) (ContinuousLinearMap.id ℂ E) 0
  covers : ∀ B ∈ 𝓝 (0 : E), ∀ᶠ g in 𝓝 (1 : G), ∃ v ∈ B, X v = g

namespace MatrixLie

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {G : Type*} [Group G] [TopologicalSpace G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

theorem ray (v : E) : HasDerivAt (fun t : ℂ => t • v) v 0 := by
  simpa only [one_smul] using (hasDerivAt_id' (0 : ℂ)).smul_const v

theorem along {f : E → F} {T : E →L[ℂ] F} {x v : E} {u : ℂ → E}
    (hf : HasFDerivAt f T x) (hu : HasDerivAt u v 0) (h : u 0 = x) :
    HasDerivAt (fun t => f (u t)) (T v) 0 := by
  subst x
  exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℂ) (l := f) 0 hf hu

theorem ofRays {f : E → F} {T : E →L[ℂ] F}
    (hf : ContDiff ℂ ∞ f)
    (h : ∀ v : E, HasDerivAt (fun t : ℂ => f (t • v)) (T v) 0) :
    HasFDerivAt f T 0 := by
  have hd := (hf.differentiable (by simp) 0).hasFDerivAt
  have he : fderiv ℂ f 0 = T := by
    apply ContinuousLinearMap.ext
    intro v
    exact (along hd (ray v) (zero_smul ℂ v)).unique (h v)
  rw [← he]
  exact hd

theorem mulAtOne {f g : ℂ → A} {x y : A}
    (hf : HasDerivAt f x 0) (hg : HasDerivAt g y 0)
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) :
    HasDerivAt (fun t => f t * g t) (x+y) 0 := by
  simpa only [hf0,hg0,one_mul,mul_one] using hf.fun_mul hg

theorem mulOne [IsTopologicalGroup G] {ι : Type*} {l : Filter ι}
    {f g : ι → G} (hf : Tendsto f l (𝓝 1)) (hg : Tendsto g l (𝓝 1)) :
    Tendsto (fun x => f x * g x) l (𝓝 1) := by
  simpa only [one_mul] using hf.mul hg

private theorem inverseZero [FiniteDimensional ℂ E] {f : E → E}
    (hd : HasStrictFDerivAt f (ContinuousLinearMap.id ℂ E) 0) :
    ∃ r : E → E, (∀ᶠ x in 𝓝 0, r (f x) = x) ∧
      (∀ᶠ y in 𝓝 (f 0), f (r y) = y) ∧
      HasStrictFDerivAt r (ContinuousLinearMap.id ℂ E) (f 0) := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let e := ContinuousLinearEquiv.refl ℂ E
  have hi : HasStrictFDerivAt f (e : E →L[ℂ] E) 0 := hd
  exact ⟨hi.localInverse f e 0,hi.eventually_left_inverse,
    hi.eventually_right_inverse,hi.to_localInverse⟩

theorem rayCommute (x : A) (s t : ℂ) : Commute (s • x) (t • x) := by
  change (s • x) * (t • x) = (t • x) * (s • x)
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm s t]

section ExponentialCalculus

variable [FiniteDimensional ℂ A] [CompleteSpace A]

theorem expSmooth : ContDiff ℂ ∞ (exp : A → A) := by
  exact contDiff_iff_contDiffAt.mpr fun x => (exp_analytic (𝕂 := ℂ) x).contDiffAt

theorem expDifferential : HasFDerivAt (exp : A → A) (ContinuousLinearMap.id ℂ A) 0 := by
  exact hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := A)

theorem expRay (x : A) : HasDerivAt (fun t : ℂ => exp (t • x)) x 0 :=
  along expDifferential (ray x) (zero_smul ℂ x)

theorem expNSmul (n : ℕ) (x : A) : exp (n • x) = exp x ^ n := by
  induction n with
  | zero => rw [zero_smul,exp_zero,pow_zero]
  | succ n ih =>
    have h : Commute (n • x) x := by
      simpa only [Nat.cast_smul_eq_nsmul,one_smul] using rayCommute x (n : ℂ) 1
    letI := NormedAlgebra.restrictScalars ℚ ℂ A
    rw [succ_nsmul,exp_add_of_commute h,ih,pow_succ]

theorem expCancel (x : A) : exp x * exp (-x) = 1 := by
  have h : Commute x (-x) := by
    change x * (-x) = (-x) * x
    rw [neg_mul,mul_neg]
  letI := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [← exp_add_of_commute h,add_neg_cancel,exp_zero]

theorem logGerm : ∃ l : A → A, l 1 = 0 ∧
    HasStrictFDerivAt l (ContinuousLinearMap.id ℂ A) 1 ∧
    (∀ᶠ x in 𝓝 0, l (exp x) = x) ∧ ∀ᶠ a in 𝓝 1, exp (l a) = a := by
  have h : HasStrictFDerivAt (exp : A → A) (ContinuousLinearMap.id ℂ A) 0 :=
    expSmooth.contDiffAt.hasStrictFDerivAt expDifferential (by simp)
  obtain ⟨l,hl,hr,hd⟩ := inverseZero h
  have h0 := hl.self_of_nhds
  rw [exp_zero] at h0 hr hd
  exact ⟨l,h0,hd,hl,hr⟩

end ExponentialCalculus

private def half : ℂ := (2 : ℂ)⁻¹

private theorem half_ne : half ≠ 0 := inv_ne_zero (by norm_num)

private theorem half_norm : ‖half‖ < 1 := by
  have h : half = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by simp [half]
  rw [h,Complex.norm_real,Real.norm_eq_abs]
  norm_num

private theorem half_sum : half + half = 1 := by
  rw [← two_mul]
  exact mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)

private theorem half_add (x : E) : half • x + half • x = x := by
  rw [← add_smul,half_sum,one_smul]

private theorem half_ball {r : ℝ} {x : E} (hx : x ∈ Metric.ball (0 : E) r) :
    half • x ∈ Metric.ball (0 : E) r := by
  rw [Metric.mem_ball,dist_zero_right] at hx ⊢
  rw [norm_smul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) half_norm.le) hx

private theorem half_limit : Tendsto (fun n : ℕ => half ^ n) atTop (𝓝[≠] (0 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one half_norm,?_⟩
  exact Eventually.of_forall fun n => pow_ne_zero n half_ne

private theorem shrinks (x : E) : Tendsto (fun n : ℕ => half ^ n • x) atTop (𝓝 0) := by
  have h : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  simpa only [zero_smul] using (tendsto_nhdsWithin_iff.mp half_limit).1.smul h

private theorem undoScale (n : ℕ) (x : E) : (2^n : ℕ) • (half^n • x) = x := by
  have h : ((2^n : ℕ) : ℂ) * half^n = 1 := by
    rw [Nat.cast_pow,← mul_pow]
    rw [show ((2 : ℕ) : ℂ) * half = 1 by norm_num [half],one_pow]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,h,one_smul]

private theorem linearFromDoubles {f : E → F} {J : E →L[ℂ] F}
    (h0 : f 0 = 0) (hd : HasFDerivAt f J 0)
    (h : ∀ᶠ x in 𝓝 0, f (x+x) = f x + f x) :
    ∀ᶠ x in 𝓝 0, f x = J x := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with x hx
  have aux (n : ℕ) : half^n • x ∈ Metric.ball (0 : E) r ∧
      f (half^n • x) = half^n • f x := by
    induction n with
    | zero => simpa only [pow_zero,one_smul] using And.intro hx (rfl : f x = f x)
    | succ n ih =>
      rw [pow_succ' half,mul_smul,mul_smul]
      have hb := half_ball ih.1
      have he := hsub hb
      change f (half • (half^n • x) + half • (half^n • x)) =
        f (half • (half^n • x)) + f (half • (half^n • x)) at he
      rw [half_add] at he
      refine ⟨hb,?_⟩
      rw [← ih.2,he,smul_add,half_add]
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp
    (along hd (ray x) (zero_smul ℂ x))).comp half_limit
  have ht' : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (J x)) := by
    apply ht.congr'
    filter_upwards with n
    simp only [Function.comp_def,zero_add,zero_smul,h0,sub_zero,(aux n).2]
    exact inv_smul_smul₀ (pow_ne_zero n half_ne) (f x)
  exact (tendsto_nhds_unique ht' tendsto_const_nhds).symm

private theorem extendExponential [FiniteDimensional ℂ A] [CompleteSpace A]
    (ρ : G →* A) (J : E →L[ℂ] A) (w : E → G)
    (hw : ∀ᶠ x in 𝓝 0, ρ (w x) = exp (J x))
    (ha : ∀ᶠ p : E × E in 𝓝 0, Commute (J p.1) (J p.2) →
      w (p.1+p.2) = w p.1 * w p.2) :
    ∃ X : E → G, X =ᶠ[𝓝 0] w ∧ (∀ v, ρ (X v) = exp (J v)) ∧
      ∀ v : E, ∀ s t : ℂ, X ((s+t) • v) = X (s • v) * X (t • v) := by
  have ht : Tendsto (fun x : E => half • x) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun x : E => half • x) := continuous_const.smul continuous_id
    simpa only [smul_zero] using hc.tendsto 0
  have hs : ∀ᶠ x in 𝓝 (0 : E), w (half • x) ^ 2 = w x := by
    filter_upwards [(ht.prodMk_nhds ht).eventually ha] with x hx
    have he : w (half • x + half • x) = w (half • x) * w (half • x) :=
      hx (Commute.refl _)
    rw [half_add] at he
    exact (pow_two _).trans he.symm
  let a (n : ℕ) (x : E) := w (half^n • x) ^ (2^n : ℕ)
  have step (n : ℕ) (x : E)
      (h : w (half • (half^n • x)) ^ 2 = w (half^n • x)) : a (n+1) x = a n x := by
    dsimp only [a]
    rw [pow_succ' half,mul_smul,pow_succ' (2 : ℕ),pow_mul,h]
  have st (x : E) : ∃ g : G, ∀ᶠ n in atTop, a n x = g := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((shrinks x).eventually hs)
    refine ⟨a N x,eventually_atTop.mpr ⟨N,?_⟩⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (step n x (hN n hn)).trans ih
  let X := fun x => Classical.choose (st x)
  have hX (x) : ∀ᶠ n in atTop, a n x = X x := Classical.choose_spec (st x)
  refine ⟨X,?_,?_,?_⟩
  · obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hs
    filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with x hx
    have aux (n : ℕ) : half^n • x ∈ Metric.ball (0 : E) r ∧ a n x = w x := by
      induction n with
      | zero => simpa only [a,pow_zero,one_smul,pow_one] using And.intro hx (rfl : w x = w x)
      | succ n ih =>
        refine ⟨?_,(step n x (hsub ih.1)).trans ih.2⟩
        rw [pow_succ' half,mul_smul]
        exact half_ball ih.1
    obtain ⟨n,hn⟩ := (hX x).exists
    exact hn.symm.trans (aux n).2
  · intro v
    obtain ⟨n,hn,he⟩ := ((hX v).and ((shrinks v).eventually hw)).exists
    rw [← hn]
    dsimp only [a]
    rw [map_pow,he,← expNSmul,← map_nsmul,undoScale]
  · intro v s t
    let y := s • v
    let z := t • v
    have scaled (u b : E) : ∀ᶠ n : ℕ in atTop,
        Commute (J (half^n • u)) (J (half^n • b)) →
        w (half^n • u + half^n • b) = w (half^n • u) * w (half^n • b) :=
      ((shrinks u).prodMk_nhds (shrinks b)).eventually ha
    obtain ⟨n,h1,h2,h3,h4,h5⟩ := ((hX (y+z)).and ((hX y).and
      ((hX z).and ((scaled y z).and (scaled z y))))).exists
    have hc : Commute (J (half^n • y)) (J (half^n • z)) := by
      simp only [y,z,map_smul,smul_smul]
      exact rayCommute (J v) _ _
    have hyz := h4 hc
    have hzy := h5 hc.symm
    have hcomm : Commute (w (half^n • y)) (w (half^n • z)) := by
      change w (half^n • y) * w (half^n • z) = w (half^n • z) * w (half^n • y)
      rw [← hyz,← hzy,add_comm]
    rw [add_smul]
    change X (y+z) = X y * X z
    rw [← h1,← h2,← h3]
    dsimp only [a]
    rw [smul_add,hyz,hcomm.mul_pow]

theorem exponential_mem {c : IdentityChart G E} {X : E → G}
    (h : c.Exponential X) (K : Subgroup G)
    (hn : ∀ᶠ g in 𝓝 (1 : G), g ∈ K) (v : E) : X v ∈ K := by
  have ht : Tendsto X (𝓝 0) (𝓝 1) := by
    simpa only [h.zero] using h.cont.tendsto
  have hp (n : ℕ) : X (half^n • v) ^ (2^n : ℕ) = X v := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_smul,pow_one]
    | succ n ih =>
      rw [pow_succ' half,mul_smul,pow_succ' (2 : ℕ),pow_mul,pow_two,
        ← h.line,half_sum,one_smul]
      exact ih
  obtain ⟨n,hn'⟩ := ((ht.comp (shrinks v)).eventually hn).exists
  rw [← hp n]
  exact K.pow_mem hn' _

private theorem projection [FiniteDimensional ℂ A]
    (J : E →L[ℂ] A) (hj : Function.Injective J) :
    ∃ P : A →L[ℂ] E, ∀ v, P (J v) = v := by
  classical
  let R := J.toLinearMap.range
  obtain ⟨B,hB⟩ := exists_isCompl R
  have ex (a : A) : ∃ x : E, a - J x ∈ B := by
    have ha : a ∈ R ⊔ B := by rw [hB.sup_eq_top]; exact trivial
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp ha
    obtain ⟨x,hx⟩ := hu
    change J x = u at hx
    refine ⟨x,?_⟩
    rw [← he,hx,add_sub_cancel_left]
    exact hv
  let p := fun a => Classical.choose (ex a)
  have hp (a) : a - J (p a) ∈ B := Classical.choose_spec (ex a)
  have unique (a : A) (x : E) (hx : a - J x ∈ B) : p a = x := by
    apply hj
    apply sub_eq_zero.mp
    have h : J (p a) - J x ∈ R ⊓ B := by
      refine ⟨R.sub_mem ⟨p a,rfl⟩ ⟨x,rfl⟩,?_⟩
      rw [show J (p a) - J x = (a - J x) - (a - J (p a)) by abel]
      exact B.sub_mem hx (hp a)
    rw [hB.inf_eq_bot] at h
    simpa using h
  let P : A →ₗ[ℂ] E := {
    toFun := p
    map_add' := by
      intro a b
      apply unique
      rw [map_add,show a + b - (J (p a) + J (p b)) =
        (a - J (p a)) + (b - J (p b)) by abel]
      exact B.add_mem (hp a) (hp b)
    map_smul' := by
      intro t a
      change p (t • a) = t • p a
      apply unique
      rw [map_smul,← smul_sub]
      exact B.smul_mem t (hp a) }
  refine ⟨P.toContinuousLinearMap,?_⟩
  intro v
  exact unique (J v) v (by rw [sub_self]; exact B.zero_mem)

/-- An injective differential suffices for local representation
coordinates. The first conclusion is the submersion argument for any
parametrization of the same differential. The second constructs the
one-parameter subgroups without assuming global faithfulness of ρ. -/
theorem localRepresentation [IsTopologicalGroup G] [FiniteDimensional ℂ E]
    [FiniteDimensional ℂ A] [CompleteSpace A]
    (c : IdentityChart G E) (ρ : G →* A) (J : E →L[ℂ] A)
    (hj : Function.Injective J)
    (hc : ContDiffAt ℂ ∞ (fun v => ρ (c.pt v)) 0)
    (hd : HasFDerivAt (fun v => ρ (c.pt v)) J 0) :
    (∀ d : E → G, d 0 = 1 → ContinuousAt d 0 →
      ContDiffAt ℂ ∞ (fun v => ρ (d v)) 0 →
      HasFDerivAt (fun v => ρ (d v)) J 0 →
      ∀ᶠ g in 𝓝 (1 : G), ∃ v, d v = g) ∧
    ∃ X : E → G, c.Exponential X ∧ ∀ v, ρ (X v) = exp (J v) := by
  obtain ⟨P,hP⟩ := projection J hj
  have hPJ : P.comp J = ContinuousLinearMap.id ℂ E := by
    apply ContinuousLinearMap.ext
    exact hP
  obtain ⟨l,hl1,hdl,hle,hel⟩ := logGerm (A := A)
  let L := fun g => l (ρ g)
  let k := fun g => P (L g)
  have dl (d : E → G) (h0 : d 0 = 1)
      (hfc : ContDiffAt ℂ ∞ (fun v => ρ (d v)) 0)
      (hfd : HasFDerivAt (fun v => ρ (d v)) J 0) :
      HasStrictFDerivAt (fun v => L (d v)) J 0 := by
    have hl : HasStrictFDerivAt l (ContinuousLinearMap.id ℂ A) (ρ (d 0)) := by
      rw [h0,map_one]
      exact hdl
    exact hl.comp 0 (hfc.hasStrictFDerivAt hfd (by simp))
  have normal (d : E → G) (h0 : d 0 = 1)
      (hfc : ContDiffAt ℂ ∞ (fun v => ρ (d v)) 0)
      (hfd : HasFDerivAt (fun v => ρ (d v)) J 0) :
      ∃ b : E → E, b 0 = 0 ∧ HasFDerivAt b (ContinuousLinearMap.id ℂ E) 0 ∧
        (∀ᶠ x in 𝓝 0, b (k (d x)) = x) ∧ ∀ᶠ x in 𝓝 0, k (d (b x)) = x := by
    have hdk : HasStrictFDerivAt (fun v => k (d v)) (P.comp J) 0 :=
      P.hasStrictFDerivAt.comp 0 (dl d h0 hfc hfd)
    rw [hPJ] at hdk
    obtain ⟨b,hb,hb',hdb⟩ := inverseZero hdk
    have hz := hb.self_of_nhds
    have hzero : k (d 0) = 0 := by simp only [k,L,h0,map_one,hl1,map_zero]
    simp only [hzero] at hz hb' hdb
    exact ⟨b,hz,hdb.hasFDerivAt,hb,hb'⟩
  obtain ⟨b,hb0,db,bl,br⟩ := normal c.pt c.pt_zero hc hd
  let w := fun v => c.pt (b v)
  have tb : Tendsto b (𝓝 0) (𝓝 0) := by
    simpa only [hb0] using db.continuousAt.tendsto
  have tw : Tendsto w (𝓝 0) (𝓝 1) := c.toOne.comp tb
  have hw0 : w 0 = 1 := by simp only [w,hb0,c.pt_zero]
  have tr : Tendsto ρ (𝓝 1) (𝓝 1) := by
    have h : Tendsto (fun v => ρ (c.pt v)) (𝓝 0) (𝓝 1) := by
      simpa only [c.pt_zero,map_one] using hd.continuousAt.tendsto
    exact (h.comp c.toZero).congr' (c.pt_read.mono fun g hg => congrArg ρ hg)
  have tl : Tendsto L (𝓝 1) (𝓝 0) := by
    have h := hdl.hasFDerivAt.continuousAt.tendsto.comp tr
    rw [hl1] at h
    exact h
  have tk : Tendsto k (𝓝 1) (𝓝 0) := by
    have h := (P.continuous.tendsto 0).comp tl
    rw [map_zero] at h
    exact h
  have wk : ∀ᶠ g in 𝓝 (1 : G), w (k g) = g := by
    filter_upwards [c.pt_read,c.toZero.eventually bl] with g hg hg'
    change b (k (c.pt (c.read g))) = c.read g at hg'
    rw [hg] at hg'
    change c.pt (b (k g)) = g
    rw [hg',hg]
  constructor
  · intro d h0 hdc hfc hfd
    obtain ⟨u,hu0,du,_,hu⟩ := normal d h0 hfc hfd
    have tu : Tendsto u (𝓝 0) (𝓝 0) := by
      simpa only [hu0] using du.continuousAt.tendsto
    have td : Tendsto d (𝓝 0) (𝓝 1) := by
      simpa only [h0] using hdc.tendsto
    filter_upwards [wk,(td.comp (tu.comp tk)).eventually wk,tk.eventually hu] with g hg hg' h
    change w (k (d (u (k g)))) = d (u (k g)) at hg'
    rw [h,hg] at hg'
    exact ⟨u (k g),hg'.symm⟩
  · let F := fun x => L (w x)
    have hF0 : F 0 = 0 := by simp only [F,L,hw0,map_one,hl1]
    have dF : HasFDerivAt F J 0 := by
      have h : HasFDerivAt (fun x => L (c.pt x)) J (b 0) := by
        rw [hb0]
        exact (dl c.pt c.pt_zero hc hd).hasFDerivAt
      exact h.comp 0 db
    have tF : Tendsto F (𝓝 0) (𝓝 0) := by
      simpa only [hF0] using dF.continuousAt.tendsto
    have hF : ∀ᶠ x in 𝓝 (0 : E), ρ (w x) = exp (F x) :=
      ((tr.comp tw).eventually hel).mono fun _ h => h.symm
    have td : Tendsto (fun x => F x + F x) (𝓝 0) (𝓝 0) := by
      simpa only [add_zero] using tF.add tF
    have hdouble : ∀ᶠ x in 𝓝 (0 : E), F (x+x) = F x + F x := by
      filter_upwards [hF,br,td.eventually hle,(mulOne tw tw).eventually wk] with x h1 h2 h3 h4
      have he : L (w x * w x) = F x + F x := by
        letI := NormedAlgebra.restrictScalars ℚ ℂ A
        change l (ρ (w x * w x)) = _
        rw [map_mul,h1,← exp_add_of_commute (Commute.refl _),h3]
      have he' : k (w x * w x) = x+x := by
        change P (L (w x * w x)) = _
        rw [he,map_add]
        exact congrArg₂ (· + ·) h2 h2
      rw [he'] at h4
      change L (w (x+x)) = _
      rw [h4,he]
    have hw : ∀ᶠ x in 𝓝 (0 : E), ρ (w x) = exp (J x) := by
      filter_upwards [hF,linearFromDoubles hF0 dF hdouble] with x hx hx'
      rw [hx,hx']
    have ha : ∀ᶠ p : E × E in 𝓝 0, Commute (J p.1) (J p.2) →
        w (p.1+p.2) = w p.1 * w p.2 := by
      have t1 : Tendsto (fun p : E × E => p.1) (𝓝 0) (𝓝 0) :=
        continuous_fst.tendsto _
      have t2 : Tendsto (fun p : E × E => p.2) (𝓝 0) (𝓝 0) :=
        continuous_snd.tendsto _
      have ts : Tendsto (fun p : E × E => p.1+p.2) (𝓝 0) (𝓝 0) := by
        simpa only [add_zero] using t1.add t2
      filter_upwards [(tw.comp ts).eventually wk,
        (mulOne (tw.comp t1) (tw.comp t2)).eventually wk,
        t1.eventually hw,t2.eventually hw,ts.eventually hw] with p h1 h2 h3 h4 h5 hp
      have he : ρ (w (p.1+p.2)) = ρ (w p.1 * w p.2) := by
        letI := NormedAlgebra.restrictScalars ℚ ℂ A
        rw [h5,map_mul,h3,h4,map_add,exp_add_of_commute hp]
      have he' : k (w (p.1+p.2)) = k (w p.1 * w p.2) :=
        congrArg (fun a => P (l a)) he
      exact h1.symm.trans ((congrArg w he').trans h2)
    obtain ⟨X,hX,hmat,hline⟩ := extendExponential ρ J w hw ha
    have hx0 := hX.self_of_nhds.trans hw0
    have hread : (fun v => c.read (X v)) =ᶠ[𝓝 0] b := by
      filter_upwards [hX,tb.eventually c.read_pt] with v hv hv'
      exact (congrArg c.read hv).trans hv'
    refine ⟨X,⟨hx0,hline,?_,db.congr_of_eventuallyEq hread,?_⟩,hmat⟩
    · change Tendsto X (𝓝 0) (𝓝 (X 0))
      rw [hx0]
      exact tw.congr' hX.symm
    · intro B hB
      filter_upwards [tk hB,tk.eventually hX,wk] with g hg he hg'
      exact ⟨k g,hg,he.trans hg'⟩

end MatrixLie
end ComplexFiberBundle.Algebra.LieAlgebras

end
