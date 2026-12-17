import ComplexFiberBundle.Algebra.LieGroups.ReductiveUniversalCoverProduct
import ComplexFiberBundle.Algebra.LieGroups.AdNilpotentBasis
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
Li–Sheng, Connections, metrics and Higgs fields on complex fiber bundles,
arXiv:2602.13838v3, proof of Lemma 3.23, lines 1455–1456.

We use the adapted identity chart of the actual commutator subgroup.
The ordered product below uses the exponential lines of a basis on which
ad is nilpotent. Each coordinate of its projected adjoint representation
is certified by a multivariate polynomial over the complex numbers.
-/

noncomputable section

open Filter Set LieAlgebra
open scoped Topology ContDiff Manifold BigOperators
open ComplexFiberBundle.Algebra.LieAlgebras
open ComplexFiberBundle.Algebra.LieAlgebras.IdentityChart
open ComplexFiberBundle.Algebra.LieAlgebras.MatrixLie

namespace ComplexFiberBundle.Algebra.LieGroups

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

private def orderedLines {D : Type*} [Monoid D] {n : ℕ}
    (Y : Fin n → ℂ → D) : List (Fin n) → (Fin n → ℂ) → D
  | [], _ => 1
  | j :: l, t => Y j (t j) * orderedLines Y l t

private lemma orderedLines_zero {D : Type*} [Monoid D] {n : ℕ}
    (Y : Fin n → ℂ → D) (hY : ∀ j, Y j 0 = 1) (l : List (Fin n)) :
    orderedLines Y l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [orderedLines,Pi.zero_apply,hY,ih,one_mul]

section Charts

variable {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Complex differentiability in the left translates of the identity chart. -/
private def inLeftCharts (c : IdentityChart D E) (f : V → D) : Prop :=
  Continuous f ∧ ∀ t, DifferentiableAt ℂ (fun s => c.read ((f t)⁻¹ * f s)) t

variable {c : IdentityChart D E}

private lemma product_inLeftCharts (hc : c.Holomorphic) {f g : V → D}
    (hf : inLeftCharts c f) (hg : inLeftCharts c g) :
    inLeftCharts c (fun s => f s * g s) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  intro t
  let a := fun s => (f t)⁻¹ * f s
  let b := fun s => (g t)⁻¹ * g s
  let q := (g t)⁻¹
  let u := fun s => c.read (a s)
  let v := fun s => c.read (b s)
  let w := fun s => c.conjugate q (u s)
  have ca : Continuous a := continuous_const.mul hf.1
  have cb : Continuous b := continuous_const.mul hg.1
  have cw : Continuous (fun s => q * a s * q⁻¹) :=
    (continuous_const.mul ca).mul continuous_const
  have ta : Tendsto a (𝓝 t) (𝓝 1) := by
    simpa only [a,inv_mul_cancel] using ca.tendsto t
  have tb : Tendsto b (𝓝 t) (𝓝 1) := by
    simpa only [b,inv_mul_cancel] using cb.tendsto t
  have tw : Tendsto (fun s => q * a s * q⁻¹) (𝓝 t) (𝓝 1) := by
    simpa only [a,inv_mul_cancel,mul_one,mul_inv_cancel] using cw.tendsto t
  have du : DifferentiableAt ℂ u t := hf.2 t
  have dv : DifferentiableAt ℂ v t := hg.2 t
  have hu : u t = 0 := by simp only [u,a,inv_mul_cancel,c.read_one]
  have hv : v t = 0 := by simp only [v,b,inv_mul_cancel,c.read_one]
  have dw : DifferentiableAt ℂ w t := by
    have h : ContDiffAt ℂ ∞ (c.conjugate q) (u t) := by
      rw [hu]
      exact hc.conj q
    exact (h.differentiableAt (by simp)).comp t du
  have hw : w t = 0 := by
    simp only [w,IdentityChart.conjugate,hu,c.pt_zero,mul_one,mul_inv_cancel,c.read_one]
  have hm : DifferentiableAt ℂ c.mulC (w t,v t) := by
    rw [hw,hv]
    exact hc.mul.differentiableAt (by simp)
  have hh : DifferentiableAt ℂ (c.mulC ∘ (fun s : V => (w s,v s))) t :=
    hm.comp t (dw.prodMk dv)
  refine (hh.hasFDerivAt.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [ta.eventually c.pt_read,tb.eventually c.pt_read,
    tw.eventually c.pt_read] with s ha hb hw'
  change c.read ((f t * g t)⁻¹ * (f s * g s)) =
    c.read (c.pt (c.read (q * c.pt (c.read (a s)) * q⁻¹)) * c.pt (c.read (b s)))
  rw [ha,hb,hw']
  simp only [a,b,q,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]

private lemma line_inLeftCharts {n : ℕ} {X : E → D} (hX : c.Exponential X)
    (j : Fin n) (v : E) :
    inLeftCharts c (fun t : Fin n → ℂ => X (t j • v)) := by
  have H (t : Fin n → ℂ) :
      ContinuousAt (fun s : Fin n → ℂ => X (s j • v)) t ∧
      DifferentiableAt ℂ (fun s : Fin n → ℂ =>
        c.read ((X (t j • v))⁻¹ * X (s j • v))) t := by
    let k := fun s : Fin n → ℂ => (s j - t j) • v
    have dk : DifferentiableAt ℂ k t := by
      let P : (Fin n → ℂ) →L[ℂ] E :=
        (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).smulRight v
      have he : k = fun s => P s - P t := by
        funext s
        exact sub_smul (s j) (t j) v
      rw [he]
      apply DifferentiableAt.sub
      · exact P.hasFDerivAt.differentiableAt
      · apply differentiableAt_const
    have k0 : k t = 0 := by simp only [k,sub_self,zero_smul]
    have line (s : Fin n → ℂ) : X (s j • v) = X (t j • v) * X (k s) := by
      dsimp only [k]
      rw [← hX.line v (t j) (s j - t j),add_comm (t j),sub_add_cancel]
    constructor
    · have he : (fun s : Fin n → ℂ => X (s j • v)) =
          fun s => X (t j • v) * X (k s) := funext line
      rw [he]
      have hx : ContinuousAt X (k t) := by
        rw [k0]
        exact hX.cont
      have hl : ContinuousAt (fun s => X (k s)) t :=
        hx.tendsto.comp dk.continuousAt.tendsto
      exact continuousAt_const.mul hl
    · have he : (fun s : Fin n → ℂ =>
          c.read ((X (t j • v))⁻¹ * X (s j • v))) =
          (fun z => c.read (X z)) ∘ k := by
        funext s
        change c.read ((X (t j • v))⁻¹ * X (s j • v)) = c.read (X (k s))
        rw [line s,inv_mul_cancel_left]
      rw [he]
      have hx : DifferentiableAt ℂ (fun z => c.read (X z)) (k t) := by
        rw [k0]
        exact hX.deriv.differentiableAt
      exact hx.comp t dk
  exact ⟨continuous_iff_continuousAt.mpr (fun t => (H t).1),fun t => (H t).2⟩

private lemma ordered_inLeftCharts {n : ℕ} (hc : c.Holomorphic)
    (Y : Fin n → ℂ → D)
    (hY : ∀ j, inLeftCharts c (fun t : Fin n → ℂ => Y j (t j)))
    (l : List (Fin n)) : inLeftCharts c (orderedLines Y l) := by
  induction l with
  | nil =>
    change inLeftCharts c (fun _ : Fin n → ℂ => (1 : D))
    refine ⟨continuous_const,?_⟩
    intro t
    apply differentiableAt_const
  | cons j l ih => exact product_inLeftCharts hc (hY j) ih

private lemma continuous_of_leftCharts (c : IdentityChart D E) (p : D → V)
    (hp : ∀ x, ContDiffAt ℂ ∞ (fun v => p (x * c.pt v)) 0) : Continuous p := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have ht : Tendsto (fun y : D => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    have h : Continuous (fun y : D => x⁻¹ * y) := continuous_const.mul continuous_id
    simpa only [inv_mul_cancel] using h.tendsto x
  have hu : Tendsto (fun v => p (x * c.pt v)) (𝓝 0) (𝓝 (p x)) := by
    simpa only [c.pt_zero,mul_one] using (hp x).continuousAt.tendsto
  refine (hu.comp (c.toZero.comp ht)).congr' ?_
  filter_upwards [ht.eventually c.pt_read] with y hy
  change p (x * c.pt (c.read (x⁻¹ * y))) = p y
  rw [hy,mul_inv_cancel_left]

private lemma derivative_throughChart
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (c : IdentityChart D E) (ρ : D → A) {J : E →L[ℂ] A}
    (hρ : HasFDerivAt (fun v => ρ (c.pt v)) J 0)
    {f : V → D} {B : V →L[ℂ] E} (h0 : f 0 = 1) (hf : ContinuousAt f 0)
    (df : HasFDerivAt (fun t => c.read (f t)) B 0) :
    HasFDerivAt (fun t => ρ (f t)) (J.comp B) 0 := by
  have hd : HasFDerivAt (fun v => ρ (c.pt v)) J (c.read (f 0)) := by
    rw [h0,c.read_one]
    exact hρ
  have ht : Tendsto f (𝓝 0) (𝓝 1) := by
    simpa only [h0] using hf.tendsto
  apply (hd.comp 0 df).congr_of_eventuallyEq
  filter_upwards [ht.eventually c.pt_read] with t h
  change c.pt (c.read (f t)) = f t at h
  exact congrArg ρ h.symm

end Charts

private lemma derivative_onLine
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {f : V → A} {T : V →L[ℂ] A} (hf : HasFDerivAt f T 0) (v : V) :
    HasDerivAt (fun z : ℂ => f (z • v)) (T v) 0 := by
  let m := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have hm : HasFDerivAt f T (m 0) := by
    rw [map_zero]
    exact hf
  have h := hm.comp 0 m.hasFDerivAt
  have he : T.comp m = (ContinuousLinearMap.id ℂ ℂ).smulRight (T v) := by
    apply ContinuousLinearMap.ext
    intro z
    exact map_smul T z v
  rw [he] at h
  exact h

/-- At the identity the product rule adds the individual velocities. -/
private lemma orderedLines_derivative {D : Type*} [Monoid D]
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {n : ℕ}
    (ρ : D →* A) (Y : Fin n → ℂ → D) (a : Fin n → A)
    (h0 : ∀ j, Y j 0 = 1)
    (hd : ∀ j (z : ℂ), HasDerivAt (fun s : ℂ => ρ (Y j (s * z))) (z • a j) 0)
    (l : List (Fin n)) (hl : l.Nodup) (t : Fin n → ℂ) :
    HasDerivAt (fun z : ℂ => ρ (orderedLines Y l (z • t)))
      (∑ j ∈ l.toFinset, t j • a j) 0 := by
  induction l with
  | nil =>
    simp only [orderedLines,map_one,List.toFinset_nil,Finset.sum_empty]
    apply hasDerivAt_const
  | cons j l ih =>
    obtain ⟨hj,hl'⟩ := List.nodup_cons.mp hl
    have hn : j ∉ l.toFinset := by simpa only [List.mem_toFinset] using hj
    rw [List.toFinset_cons,Finset.sum_insert hn]
    simp only [orderedLines,map_mul,Pi.smul_apply,smul_eq_mul]
    have hmul := (hd j (t j)).mul (ih hl')
    simp only [zero_mul,zero_smul,h0,orderedLines_zero Y h0,map_one,
      one_mul,mul_one,add_comm] at hmul
    exact hmul

/-- The exponential series truncates in the endomorphism algebra itself. -/
private lemma finite_nilpotent_exp
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (a : A) (ha : IsNilpotent a) :
    ∃ (m : ℕ) (B : ℕ → A), ∀ z : ℂ,
      NormedSpace.exp (z • a) = ∑ k ∈ Finset.range m, z ^ k • B k := by
  obtain ⟨m,hm⟩ := ha
  let B := fun k : ℕ => (k.factorial : ℂ)⁻¹ • a ^ k
  refine ⟨m,B,?_⟩
  intro z
  have hsum : NormedSpace.exp (z • a) =
      ∑' k : ℕ, (k.factorial : ℂ)⁻¹ • (z • a) ^ k := by
    exact congrFun (NormedSpace.exp_eq_tsum ℂ) (z • a)
  have he (k : ℕ) : (k.factorial : ℂ)⁻¹ • (z • a) ^ k = z ^ k • B k := by
    rw [smul_pow]
    exact smul_comm ((k.factorial : ℂ)⁻¹) (z ^ k) (a ^ k)
  simp only [hsum,he]
  apply tsum_eq_sum
  intro k hk
  have hle : m ≤ k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hle
  simp only [B,pow_add,hm,zero_mul,smul_zero]

/-- Testing against linear functionals permits induction on an ordered
product without assuming that the endomorphism algebra is commutative. -/
private lemma orderedLines_polynomial {D : Type*} [Monoid D]
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {n : ℕ}
    (ρ : D →* A) (Y : Fin n → ℂ → D) (a : Fin n → A)
    (hY : ∀ j z, ρ (Y j z) = NormedSpace.exp (z • a j))
    (hn : ∀ j, IsNilpotent (a j)) (l : List (Fin n)) (w : A →ₗ[ℂ] ℂ) :
    ∃ Q : MvPolynomial (Fin n) ℂ, ∀ t,
      w (ρ (orderedLines Y l t)) = MvPolynomial.eval t Q := by
  classical
  induction l generalizing w with
  | nil =>
    refine ⟨MvPolynomial.C (w 1),?_⟩
    intro t
    simp only [orderedLines,map_one,MvPolynomial.eval_C]
  | cons j l ih =>
    obtain ⟨m,B,hB⟩ := finite_nilpotent_exp (a j) (hn j)
    have aux (k : ℕ) : ∃ Q : MvPolynomial (Fin n) ℂ, ∀ t,
        w (B k * ρ (orderedLines Y l t)) = MvPolynomial.eval t Q :=
      ih (w.comp (LinearMap.mul ℂ A (B k)))
    let P (k : ℕ) := (aux k).choose
    have hP (k : ℕ) (t : Fin n → ℂ) :
        w (B k * ρ (orderedLines Y l t)) = MvPolynomial.eval t (P k) :=
      (aux k).choose_spec t
    refine ⟨∑ k ∈ Finset.range m, MvPolynomial.X j ^ k * P k,?_⟩
    intro t
    change w (ρ (Y j (t j) * orderedLines Y l t)) = _
    rw [map_mul,hY j (t j),hB (t j),Finset.sum_mul,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_mul_assoc,map_smul,smul_eq_mul,hP k t,map_mul,map_pow,MvPolynomial.eval_X]

private lemma adjoint_nilpotent_frame
    {D : Type*} [Group D] [TopologicalSpace D]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (c : IdentityChart D E) (i : L ≃ₗ[ℂ] E) (hi : c.Models i)
    (hr : LieAlgebra.radical ℂ L = ⊥) :
    Function.Injective c.infinitesimal ∧
    ∃ b : Module.Basis (Fin (Module.finrank ℂ L)) ℂ E,
      ∀ j, IsNilpotent (c.infinitesimal (b j)) := by
  let J := c.infinitesimal
  have act (x y : L) : J (i x) (i y) = i ⁅x,y⁆ := (hi x y).symm
  have hj : Function.Injective J := by
    intro x y hxy
    obtain ⟨z,hz⟩ := i.surjective (x - y)
    have hJ : J (i z) = 0 := by rw [hz,map_sub,hxy,sub_self]
    have hz' (u : L) : ⁅z,u⁆ = 0 := by
      apply i.injective
      rw [← act z u,hJ]
      exact (map_zero i).symm
    have hzc : z ∈ LieAlgebra.center ℂ L := by
      change ∀ u : L, ⁅u,z⁆ = 0
      intro u
      rw [← lie_skew,hz' u,neg_zero]
    have hzr : z ∈ LieAlgebra.radical ℂ L := LieAlgebra.center_le_radical ℂ L hzc
    rw [hr] at hzr
    have hz0 : z = 0 := by simpa using hzr
    apply sub_eq_zero.mp
    rw [← hz,hz0,map_zero]
  have hn (x : L) (hx : IsNilpotent (LieAlgebra.ad ℂ L x)) :
      IsNilpotent (J (i x)) := by
    let a : Module.End ℂ L := LieAlgebra.ad ℂ L x
    have hpow (k : ℕ) (y : L) : (J (i x) ^ k) (i y) = i ((a ^ k) y) := by
      induction k with
      | zero => rw [pow_zero,pow_zero] <;> rfl
      | succ k ih =>
        rw [pow_succ',pow_succ']
        change J (i x) ((J (i x) ^ k) (i y)) = i (a ((a ^ k) y))
        rw [ih]
        exact act x ((a ^ k) y)
    obtain ⟨k,hk⟩ := hx
    change a ^ k = 0 at hk
    refine ⟨k,?_⟩
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨y,rfl⟩ := i.surjective v
    change (J (i x) ^ k) (i y) = (0 : E)
    rw [hpow k y,hk]
    exact map_zero i
  obtain ⟨X,hX⟩ := exists_ad_nilpotent_basis L hr
  refine ⟨hj,X.map i,?_⟩
  intro j
  rw [Module.Basis.map_apply]
  exact hn (X j) (hX j)

/-- Extend the coordinate map on the image of the infinitesimal adjoint
representation to the entire ambient vector space. -/
private lemma normalize_adjoint_frame
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (J : E →L[ℂ] A)
    (hj : Function.Injective J) :
    ∃ u : A →L[ℂ] (Fin n → ℂ), ∀ t : Fin n → ℂ,
      u (∑ j, t j • J (b j)) = t := by
  classical
  have hs : ∃ P : A →ₗ[ℂ] E, P.comp J.toLinearMap = LinearMap.id := by
    apply LinearMap.exists_leftInverse_of_injective
    rw [LinearMap.ker_eq_bot]
    exact hj
  obtain ⟨P,hcomp⟩ := hs
  have hP (v : E) : P (J.toLinearMap v) = v := DFunLike.congr_fun hcomp v
  refine ⟨(b.equivFun.toLinearMap.comp P).toContinuousLinearMap,?_⟩
  intro t
  have he : J (b.equivFun.symm t) = ∑ j, t j • J (b j) := by
    rw [b.equivFun_symm_apply,map_sum]
    simp only [map_smul]
  rw [← he]
  change b.equivFun (P (J.toLinearMap (b.equivFun.symm t))) = t
  rw [hP (b.equivFun.symm t),b.equivFun.apply_symm_apply]

private lemma semisimple_polynomial_pair
    {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (c : IdentityChart D E) (hc : c.Holomorphic)
    (i : L ≃ₗ[ℂ] E) (hi : c.Models i) (hr : LieAlgebra.radical ℂ L = ⊥) :
    let n := Module.finrank ℂ L
    ∃ (Φ : (Fin n → ℂ) → D) (p : D → Fin n → ℂ),
      Continuous Φ ∧
      (∀ t, DifferentiableAt ℂ (fun s => c.read ((Φ t)⁻¹ * Φ s)) t) ∧
      Continuous p ∧ (∀ y, ContDiffAt ℂ ∞ (fun v => p (y * c.pt v)) 0) ∧
      Φ 0 = 1 ∧ p 1 = 0 ∧
      (∃ Q : Fin n → MvPolynomial (Fin n) ℂ,
        ∀ t j, p (Φ t) j = MvPolynomial.eval t (Q j)) ∧
      HasFDerivAt (p ∘ Φ) (ContinuousLinearMap.id ℂ (Fin n → ℂ)) 0 := by
  classical
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let n := Module.finrank ℂ L
  let J := c.infinitesimal
  let ρ := c.adjointHom hc
  obtain ⟨hj,b,hn⟩ := adjoint_nilpotent_frame c i hi hr
  have hcρ : ContDiffAt ℂ ∞ (fun v => ρ (c.pt v)) 0 := adjointSmooth hc
  have hdρ : HasFDerivAt (fun v => ρ (c.pt v)) J 0 :=
    (hcρ.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨_,X,hX,hXρ⟩ := localRepresentation c ρ J hj hcρ hdρ
  let a : Fin n → (E →L[ℂ] E) := fun j => J (b j)
  let Y : Fin n → ℂ → D := fun j z => X (z • b j)
  have hY0 (j : Fin n) : Y j 0 = 1 := by
    simp only [Y,zero_smul,hX.zero]
  let Φ := orderedLines Y (List.finRange n)
  have hΦ : inLeftCharts c Φ :=
    ordered_inLeftCharts hc Y (fun j => line_inLeftCharts hX j (b j)) (List.finRange n)
  have hΦ0 : Φ 0 = 1 := orderedLines_zero Y hY0 (List.finRange n)
  obtain ⟨u,hu⟩ := normalize_adjoint_frame b J hj
  let p := fun y : D => u (ρ y - 1)
  have hp (y : D) : ContDiffAt ℂ ∞ (fun v => p (y * c.pt v)) 0 := by
    have h : ContDiffAt ℂ ∞ (fun v => ρ y * ρ (c.pt v) - 1) 0 := by
      apply ContDiffAt.sub
      · apply ContDiffAt.mul
        · apply contDiffAt_const
        · exact hcρ
      · apply contDiffAt_const
    simp only [p,map_mul]
    exact u.contDiff.contDiffAt.comp 0 h
  refine ⟨Φ,p,hΦ.1,hΦ.2,continuous_of_leftCharts c p hp,hp,hΦ0,?_,?_,?_⟩
  · simp only [p,map_one,sub_self,map_zero]
  · have hAd (j : Fin n) (z : ℂ) :
        ρ (Y j z) = NormedSpace.exp (z • a j) := by
      simp only [Y,a,hXρ,map_smul]
    have hcoord (j : Fin n) : ∃ Q : MvPolynomial (Fin n) ℂ,
        ∀ t, p (Φ t) j = MvPolynomial.eval t Q := by
      let π : (Fin n → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj j
      obtain ⟨Q,hQ⟩ := orderedLines_polynomial ρ Y a hAd hn (List.finRange n)
        (π.comp u.toLinearMap)
      have hq (t : Fin n → ℂ) : u (ρ (Φ t)) j = MvPolynomial.eval t Q := hQ t
      refine ⟨Q - MvPolynomial.C (u 1 j),?_⟩
      intro t
      simp only [p,map_sub,Pi.sub_apply,hq,MvPolynomial.eval_C]
    exact ⟨fun j => (hcoord j).choose,fun t j => (hcoord j).choose_spec t⟩
  · have dX : HasFDerivAt (fun v => ρ (X v)) J 0 := by
      have h := derivative_throughChart c ρ hdρ (f := X) hX.zero hX.cont hX.deriv
      have he : J.comp (ContinuousLinearMap.id ℂ E) = J := by
        apply ContinuousLinearMap.ext
        intro v
        rfl
      rw [he] at h
      exact h
    have dY (j : Fin n) (z : ℂ) :
        HasDerivAt (fun s : ℂ => ρ (Y j (s * z))) (z • a j) 0 := by
      simpa only [Y,a,mul_smul,map_smul] using derivative_onLine dX (z • b j)
    have dc : DifferentiableAt ℂ (fun t => c.read (Φ t)) 0 := by
      simpa only [hΦ0,inv_one,one_mul] using hΦ.2 0
    let T := fderiv ℂ (fun t => ρ (Φ t)) 0
    have dT : HasFDerivAt (fun t => ρ (Φ t)) T 0 :=
      (derivative_throughChart c ρ hdρ (f := Φ) hΦ0 hΦ.1.continuousAt
        dc.hasFDerivAt).differentiableAt.hasFDerivAt
    have hid : u.comp T = ContinuousLinearMap.id ℂ (Fin n → ℂ) := by
      apply ContinuousLinearMap.ext
      intro t
      have hlist : (List.finRange n).Nodup := by apply List.nodup_finRange
      have hline := orderedLines_derivative ρ Y a hY0 dY (List.finRange n) hlist t
      have hall : (List.finRange n).toFinset = Finset.univ := by
        ext j
        simp
      rw [hall] at hline
      have he : T t = ∑ j, t j • a j := (derivative_onLine dT t).unique hline
      change u (T t) = t
      rw [he]
      exact hu t
    rw [← hid]
    exact u.hasFDerivAt.comp 0 (dT.sub_const 1)

/-- The central subgroup needed by the covering decomposition is canonical. -/
private lemma central_identity_subgroup (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    ∃ Z : Subgroup G, (Z : Set G) =
      connectedComponentIn (Subgroup.center G : Set G) (1 : G) := by
  let H := Subgroup.center G
  let S := connectedComponentIn (H : Set G) (1 : G)
  have hc : IsPreconnected S := by apply isPreconnected_connectedComponentIn
  have hs : S ⊆ (H : Set G) := by apply connectedComponentIn_subset
  have hone : (1 : G) ∈ S := by
    apply mem_connectedComponentIn
    exact H.one_mem
  have keep {W : Set G} (hw : IsPreconnected W) (h1 : (1 : G) ∈ W)
      (hwH : W ⊆ (H : Set G)) : W ⊆ S := by
    apply hw.subset_connectedComponentIn <;> assumption
  refine ⟨{ carrier := S, one_mem' := hone, mul_mem' := ?_, inv_mem' := ?_ },rfl⟩
  · intro a b ha hb
    have hm : IsPreconnected ((fun p : G × G => p.1 * p.2) '' (S ×ˢ S)) :=
      (hc.prod hc).image _ continuous_mul.continuousOn
    refine keep hm ⟨(1,1),⟨hone,hone⟩,one_mul _⟩ ?_ ⟨(a,b),⟨ha,hb⟩,rfl⟩
    rintro _ ⟨p,hp,rfl⟩
    exact H.mul_mem (hs hp.1) (hs hp.2)
  · intro a ha
    have hm : IsPreconnected ((fun y : G => y⁻¹) '' S) :=
      hc.image _ continuous_inv.continuousOn
    refine keep hm ⟨1,hone,inv_one⟩ ?_ ⟨a,ha,rfl⟩
    rintro _ ⟨y,hy,rfl⟩
    exact H.inv_mem (hs hy)

/-- Polynomial coordinates on the derived subgroup of a connected complex
reductive group in its finite central quotient presentation.

The adapted chart identifies the tangent space of D with E and hence
with L by i. Holomorphy of Φ is expressed in the chart centered at Φ t,
and holomorphy of p in the left-translated chart centered at each y.
The last two assertions give actual multivariate coordinate polynomials
and the identity complex differential at the origin. -/
theorem derivedAdjointPolynomialMap
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] [ChartedSpace F G] [LieGroup 𝓘(ℂ,F) ⊤ G]
    {S : Type*} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [T2Space S]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E S] [LieGroup 𝓘(ℂ,E) ⊤ S]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (r : ℕ) (i : L ≃ₗ[ℂ] E)
    (hbracket : (originChart E S).Models i)
    (hr : LieAlgebra.radical ℂ L = ⊥)
    (q : (Fin r → ℂ)ˣ × S →* G)
    (hq : Function.Surjective q ∧ Continuous q ∧ IsOpenMap q ∧ Finite q.ker ∧
      (∀ y : (Fin r → ℂ)ˣ × S, q y = 1 →
        ∀ x : (Fin r → ℂ)ˣ × S, y * x = x * y) ∧
      ContDiffAt ℂ ⊤ (fun p : (Fin r → ℂ) × E =>
        chartAt F (1 : G)
          (q (complexTorusExponential p.1,(originChart E S).pt p.2))) 0) :
    let D := MatrixLie.words G
    let n := Module.finrank ℂ L
    D = Subgroup.closure {z : G | ∃ x y : G, x * y * x⁻¹ * y⁻¹ = z} ∧
    IsConnected (D : Set G) ∧
    ∃ (g : IdentityChart G ((Fin r → ℂ) × E)) (d : IdentityChart D E),
      AdaptedSubgroupCharts F r D g d ∧ d.Models i ∧
      ∃ (Φ : (Fin n → ℂ) → D) (p : D → Fin n → ℂ),
        Continuous Φ ∧
        (∀ t, DifferentiableAt ℂ (fun s => d.read ((Φ t)⁻¹ * Φ s)) t) ∧
        Continuous p ∧ (∀ y, ContDiffAt ℂ ∞ (fun v => p (y * d.pt v)) 0) ∧
        Φ 0 = 1 ∧ p 1 = 0 ∧
        (∃ Q : Fin n → MvPolynomial (Fin n) ℂ,
          ∀ t j, p (Φ t) j = MvPolynomial.eval t (Q j)) ∧
        HasFDerivAt (p ∘ Φ) (ContinuousLinearMap.id ℂ (Fin n → ℂ)) 0 := by
  obtain ⟨Z,hZ⟩ := central_identity_subgroup G
  obtain ⟨hD,hconn,⟨g,d,_,had,hdi,_⟩,_⟩ :=
    reductiveUniversalCoverProduct.{_, _, 0, 0, 0, 0, 0, 0, _, _, _}
      (F := F) r i hbracket hr q hq Z hZ
  exact ⟨hD,hconn,g,d,had,hdi,semisimple_polynomial_pair d had.2.1 i hdi hr⟩

end ComplexFiberBundle.Algebra.LieGroups

end