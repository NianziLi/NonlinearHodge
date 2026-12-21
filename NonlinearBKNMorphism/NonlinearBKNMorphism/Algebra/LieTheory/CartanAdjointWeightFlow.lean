import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.Linarith

noncomputable section

open Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow

/- Li–Sheng, arXiv:2602.13838v3, §5, G-harmonic metrics and Higgs
bundles, line 1986. This is the real-weight step in the bounded-displacement
argument for Theorem 5.16. The group is presented in exponential coordinates.
The model E identifies with its complex tangent space at the identity.
Only compactness of K and membership of A in i Lie(K) enter this step. -/

/-- Multiplication in left translates of the exponential chart. For charts
centered at a and b, the chart centered at ab gives this expression with
parameter g = b⁻¹. -/
def chartProduct {G E : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace E] (e : OpenPartialHomeomorph E G) (g : G)
    (p : E × E) : E :=
  e.symm (g * e p.1 * g⁻¹ * e p.2)

/-- Exponential coordinates for a complex Lie group. The global exponential
is a local chart at zero and is a one-parameter subgroup on each real line.
The last field spells out twice complex differentiability of multiplication
in the translated charts. In these coordinates the curve exp(tX) has
coordinate tX near zero, fixing the identification of tangent vectors. -/
structure ExpChart (G E : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] where
  exp : OpenPartialHomeomorph E G
  zero_mem : (0 : E) ∈ exp.source
  exp_zero : exp 0 = 1
  exp_add : ∀ (X : E) (s t : ℝ), exp ((s + t) • X) = exp (s • X) * exp (t • X)
  mul_chart : ∀ g : G, ∀ᶠ p in 𝓝 (0 : E × E),
    DifferentiableAt ℂ (chartProduct exp g) p ∧
    DifferentiableAt ℂ (fderiv ℂ (chartProduct exp g)) p

namespace ExpChart

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  (c : ExpChart G E)

/-- The real Lie algebra of a closed subgroup in exponential coordinates. -/
def realLie (K : Subgroup G) : Set E :=
  {X | ∀ t : ℝ, c.exp (t • X) ∈ K}

def conjugation (g : G) (v : E) : E :=
  c.exp.symm (g * c.exp v * g⁻¹)

/-- Differential at the identity of conjugation by g. -/
def Ad (g : G) : E →L[ℂ] E :=
  fderiv ℂ (c.conjugation g) 0

/-- The adjoint Lie algebra action, defined by differentiating Ad. -/
def ad (X : E) : Module.End ℂ E :=
  (fderiv ℂ (fun x : E => c.Ad (c.exp x)) 0 X).toLinearMap

private theorem log_one : c.exp.symm (1 : G) = 0 := by
  simpa only [c.exp_zero] using c.exp.left_inv c.zero_mem

private theorem one_mem : (1 : G) ∈ c.exp.target := by
  simpa only [c.exp_zero] using c.exp.map_source c.zero_mem

private theorem exp_neg (x : E) : c.exp (-x) = (c.exp x)⁻¹ := by
  have h : c.exp x * c.exp (-x) = 1 := by
    simpa only [add_neg_cancel, zero_smul, neg_smul, one_smul, c.exp_zero]
      using (c.exp_add x 1 (-1)).symm
  apply mul_left_cancel (a := c.exp x)
  rw [h, mul_inv_cancel]

private theorem conjugation_diff (g : G) :
    DifferentiableAt ℂ (c.conjugation g) (0 : E) := by
  let i := ContinuousLinearMap.inl ℂ E E
  have h : DifferentiableAt ℂ (chartProduct c.exp g) (i 0) :=
    (c.mul_chart g).self_of_nhds.1
  have d := h.comp (0 : E) i.differentiableAt
  change DifferentiableAt ℂ
    (fun y : E => c.exp.symm (g * c.exp y * g⁻¹ * c.exp 0)) 0 at d
  change DifferentiableAt ℂ
    (fun y : E => c.exp.symm (g * c.exp y * g⁻¹)) 0
  simpa only [c.exp_zero, mul_one] using d

private theorem Ad_one (v : E) : c.Ad 1 v = v := by
  have h : HasFDerivAt (c.conjugation 1) (ContinuousLinearMap.id ℂ E) 0 := by
    refine (ContinuousLinearMap.id ℂ E).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [c.exp.open_source.mem_nhds c.zero_mem] with x hx
    simp only [conjugation, one_mul, inv_one, mul_one, c.exp.left_inv hx,
      ContinuousLinearMap.id_apply]
  exact congrArg (fun L : E →L[ℂ] E => L v) h.fderiv

private theorem ad_smul (z : ℂ) (X v : E) :
    c.ad (z • X) v = z • c.ad X v :=
  congrArg (fun L : E →L[ℂ] E => L v)
    (map_smul (fderiv ℂ (fun x : E => c.Ad (c.exp x)) 0) z X)

private theorem ad_neg (X v : E) : c.ad (-X) v = -(c.ad X v) :=
  congrArg (fun L : E →L[ℂ] E => L v)
    (map_neg (fderiv ℂ (fun x : E => c.Ad (c.exp x)) 0) X)

variable [IsTopologicalGroup G]

private theorem Ad_mul (g h : G) (v : E) :
    c.Ad (g * h) v = c.Ad g (c.Ad h v) := by
  have h0 : c.conjugation h 0 = 0 := by
    simp [conjugation, c.exp_zero, c.log_one]
  have dg : HasFDerivAt (c.conjugation g) (c.Ad g) (c.conjugation h 0) := by
    rw [h0]
    exact (c.conjugation_diff g).hasFDerivAt
  have dh : HasFDerivAt (c.conjugation h) (c.Ad h) 0 :=
    (c.conjugation_diff h).hasFDerivAt
  have hc : ContinuousAt (fun x : E => h * c.exp x * h⁻¹) 0 :=
    (continuousAt_const.mul (c.exp.continuousAt c.zero_mem)).mul continuousAt_const
  have hm : ∀ᶠ x in 𝓝 (0 : E), h * c.exp x * h⁻¹ ∈ c.exp.target :=
    hc.tendsto.eventually (c.exp.open_target.mem_nhds (by
      simpa only [c.exp_zero, mul_one, mul_inv_cancel] using c.one_mem))
  have dd : HasFDerivAt (c.conjugation (g * h)) ((c.Ad g).comp (c.Ad h)) 0 := by
    refine (dg.comp (0 : E) dh).congr_of_eventuallyEq ?_
    filter_upwards [hm] with x hx
    simp only [Function.comp_apply, conjugation, c.exp.right_inv hx]
    simp only [mul_inv_rev, mul_assoc]
  exact congrArg (fun L : E →L[ℂ] E => L v) dd.fderiv

/-- Differentiate the two multiplications in exp(x) exp(y) exp(-x).
This gives differentiability of the adjoint representation in the chart. -/
private theorem diffAd :
    DifferentiableAt ℂ (fun x : E => c.Ad (c.exp x)) 0 := by
  let m : E × E → E := fun p => c.exp.symm (c.exp p.1 * c.exp p.2)
  let i := ContinuousLinearMap.inl ℂ E E
  let j := ContinuousLinearMap.inr ℂ E E
  let k : E →L[ℂ] E × E :=
    (ContinuousLinearMap.id ℂ E).prod (-(ContinuousLinearMap.id ℂ E))
  have eqm : chartProduct c.exp (1 : G) = m := by
    funext p
    simp [chartProduct, m]
  have hm := c.mul_chart 1
  rw [eqm] at hm
  have near (p : E →L[ℂ] E × E) :
      ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ m (p x) := by
    have ht : Tendsto p (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using p.continuous.tendsto (0 : E)
    exact ht.eventually (hm.mono fun _ h => h.1)
  have dd (p q : E →L[ℂ] E × E) :
      DifferentiableAt ℂ (fun x : E => (fderiv ℂ m (p x)).comp q) 0 := by
    have h : DifferentiableAt ℂ (fderiv ℂ m) (p 0) := by
      rw [map_zero]
      exact hm.self_of_nhds.2
    have hq : DifferentiableAt ℂ (fun _ : E => q) 0 := by
      apply differentiableAt_const
    exact (h.comp (0 : E) p.differentiableAt).clm_comp hq
  refine ((dd k i).clm_comp (dd i j)).congr_of_eventuallyEq ?_
  filter_upwards [c.exp.open_source.mem_nhds c.zero_mem, near i, near k]
    with x hx hi hk
  have d₁ : HasFDerivAt (fun y : E => (x, y)) j 0 := by
    have h : HasFDerivAt (fun _ : E => x) (0 : E →L[ℂ] E) 0 := by
      apply hasFDerivAt_const
    exact h.prodMk (ContinuousLinearMap.id ℂ E).hasFDerivAt
  let rightSlice : E → E × E := fun y => (y, -x)
  have d₂ : HasFDerivAt rightSlice i x := by
    have h : HasFDerivAt (fun _ : E => -x) (0 : E →L[ℂ] E) x := by
      apply hasFDerivAt_const
    exact (ContinuousLinearMap.id ℂ E).hasFDerivAt.prodMk h
  have h₁ : HasFDerivAt (fun y : E => m (x, y))
      ((fderiv ℂ m (i x)).comp j) 0 :=
    hi.hasFDerivAt.comp (0 : E) d₁
  have h₂ : HasFDerivAt (fun y : E => m (y, -x))
      ((fderiv ℂ m (k x)).comp i) (m (x, 0)) := by
    have hz : m (x, 0) = x := by
      simp [m, c.exp_zero, c.exp.left_inv hx]
    rw [hz]
    have hs : HasFDerivAt m (fderiv ℂ m (k x)) (rightSlice x) :=
      hk.hasFDerivAt
    exact hs.comp x d₂
  have hc : ContinuousAt (fun y : E => c.exp x * c.exp y) 0 :=
    continuousAt_const.mul (c.exp.continuousAt c.zero_mem)
  have ht : ∀ᶠ y in 𝓝 (0 : E), c.exp x * c.exp y ∈ c.exp.target :=
    hc.tendsto.eventually (c.exp.open_target.mem_nhds (by
      simpa only [c.exp_zero, mul_one] using c.exp.map_source hx))
  have he : c.conjugation (c.exp x) =ᶠ[𝓝 (0 : E)]
      (fun y : E => m (m (x, y), -x)) := by
    filter_upwards [ht] with y hy
    simp only [conjugation, m, c.exp.right_inv hy, c.exp_neg]
  exact ((h₂.comp (0 : E) h₁).congr_of_eventuallyEq he).fderiv

private theorem orbit_continuous (v : E) :
    Continuous (fun g : G => c.Ad g v) := by
  rw [continuous_iff_continuousAt]
  intro g
  have ht : Tendsto (fun h : G => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    have h : Continuous (fun a : G => g⁻¹ * a) := continuous_const.mul continuous_id
    simpa only [inv_mul_cancel] using h.tendsto g
  have hl : Tendsto c.exp.symm (𝓝 (1 : G)) (𝓝 (0 : E)) := by
    simpa only [c.log_one] using (c.exp.symm.continuousAt c.one_mem).tendsto
  let L : (E →L[ℂ] E) →L[ℂ] E := ContinuousLinearMap.apply ℂ E v
  have hv : Tendsto (fun x : E => c.Ad (c.exp x) v) (𝓝 0) (𝓝 v) := by
    have h : Tendsto (fun x : E => c.Ad (c.exp x) v) (𝓝 0)
        (𝓝 (c.Ad (c.exp 0) v)) :=
      (L.continuous.tendsto (c.Ad (c.exp 0))).comp c.diffAd.continuousAt.tendsto
    simpa only [c.exp_zero, c.Ad_one] using h
  have hm : ∀ᶠ h in 𝓝 g, g⁻¹ * h ∈ c.exp.target :=
    ht.eventually (c.exp.open_target.mem_nhds c.one_mem)
  change Tendsto (fun h : G => c.Ad h v) (𝓝 g) (𝓝 (c.Ad g v))
  refine (((c.Ad g).continuous.tendsto v).comp (hv.comp (hl.comp ht))).congr' ?_
  filter_upwards [hm] with h hh
  change c.Ad g (c.Ad (c.exp (c.exp.symm (g⁻¹ * h))) v) = c.Ad h v
  rw [c.exp.right_inv hh, ← c.Ad_mul, ← mul_assoc, mul_inv_cancel, one_mul]

variable [IsScalarTower ℝ ℂ E]

private theorem velocity (X v : E) :
    HasDerivAt (fun t : ℝ => c.Ad (c.exp (t • X)) v) (c.ad X v) 0 := by
  let L : (E →L[ℂ] E) →L[ℂ] E := ContinuousLinearMap.apply ℂ E v
  let D := fderiv ℂ (fun x : E => c.Ad (c.exp x)) 0
  have h : HasFDerivAt (fun x : E => c.Ad (c.exp x) v) (L.comp D) 0 :=
    L.hasFDerivAt.comp (0 : E) c.diffAd.hasFDerivAt
  have hr : HasFDerivAt (fun x : E => c.Ad (c.exp x) v)
      ((L.comp D).restrictScalars ℝ) ((0 : ℝ) • X) := by
    rw [zero_smul]
    exact h.restrictScalars ℝ
  have ht : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const X
  exact hr.comp_hasDerivAt (0 : ℝ) ht

/-- Differentiate the one-parameter identity F(s) = F(t) F(s-t) at s = t. -/
private theorem flow_deriv (X v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => c.Ad (c.exp (s • X)) v)
      (c.Ad (c.exp (t • X)) (c.ad X v)) t := by
  let L := (c.Ad (c.exp (t • X))).restrictScalars ℝ
  let f : ℝ → E := fun r => L (c.Ad (c.exp (r • X)) v)
  let shiftTime : ℝ → ℝ := fun s => s - t
  have df : HasDerivAt f (L (c.ad X v)) (shiftTime t) := by
    change HasDerivAt f (L (c.ad X v)) (t - t)
    rw [sub_self]
    exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (c.velocity X v)
  have ds : HasDerivAt shiftTime 1 t :=
    (hasDerivAt_id' t).sub_const t
  have dh : HasDerivAt (f ∘ shiftTime) (L (c.ad X v)) t := by
    simpa only [Function.comp_def, one_smul] using df.scomp t ds
  refine dh.congr_of_eventuallyEq ?_
  filter_upwards with s
  change c.Ad (c.exp (s • X)) v =
    c.Ad (c.exp (t • X)) (c.Ad (c.exp ((s - t) • X)) v)
  rw [← c.Ad_mul, ← c.exp_add, add_comm t, sub_add_cancel]

/-- Solve the scalar weight equation by the integrating factor exp(-tr). -/
private theorem on_weight (A v : E) (t r : ℝ)
    (hv : v ∈ (c.ad A).eigenspace (r : ℂ)) :
    c.Ad (c.exp (t • A)) v = Real.exp (t * r) • v := by
  rw [Module.End.mem_eigenspace_iff] at hv
  let F : ℝ → E := fun s => c.Ad (c.exp (s • A)) v
  have coe_smul (x : E) : (r : ℂ) • x = r • x := by
    change algebraMap ℝ ℂ r • x = r • x
    rw [← mul_one (algebraMap ℝ ℂ r), ← Algebra.smul_def, smul_assoc, one_smul]
  have dF (s : ℝ) : HasDerivAt F (r • F s) s := by
    have h := c.flow_deriv A v s
    rw [hv, map_smul, coe_smul] at h
    exact h
  have dz (s : ℝ) : HasDerivAt
      (fun q : ℝ => Real.exp (q * -r) • F q) (0 : E) s := by
    have de : HasDerivAt (fun q : ℝ => Real.exp (q * -r))
        (Real.exp (s * -r) * -r) s := by
      simpa only [one_mul] using ((hasDerivAt_id' s).mul_const (-r)).exp
    change HasDerivAt ((fun q : ℝ => Real.exp (q * -r)) • F) (0 : E) s
    simpa only [smul_smul, mul_neg, neg_smul, add_neg_cancel, neg_add_cancel]
      using de.smul (dF s)
  have h := is_const_of_deriv_eq_zero (fun s => (dz s).differentiableAt)
    (fun s => (dz s).deriv) t 0
  have h0 : F 0 = v := by
    simp only [F, zero_smul, c.exp_zero, c.Ad_one]
  change Real.exp (t * -r) • F t = Real.exp (0 * -r) • F 0 at h
  rw [zero_mul, Real.exp_zero, one_smul, h0] at h
  change F t = Real.exp (t * r) • v
  calc
    F t = (Real.exp (t * r) * Real.exp (t * -r)) • F t := by
      rw [← Real.exp_add, mul_neg, add_neg_cancel, Real.exp_zero, one_smul]
    _ = Real.exp (t * r) • v := by rw [← smul_smul, h]

end ExpChart

/-- Haar averaging of a Hermitian form in linear coordinates. The maps R j
are the coordinate maps after the inverse group action. -/
private theorem haarForm {J V W : Type*} [Group J] [TopologicalSpace J]
    [IsTopologicalGroup J] [T2Space J] [CompactSpace J]
    [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (R : J → V →ₗ[ℂ] W) (hR : ∀ x, Continuous (fun j => R j x))
    (hne : ∀ x, x ≠ 0 → R 1 x ≠ 0) (ρ : J → V → V)
    (ht : ∀ a b x, R b (ρ a x) = R (a⁻¹ * b) x) :
    ∃ B : V → V →ₗ[ℂ] ℂ,
      (∀ x y, B x y = conj (B y x)) ∧
      (∀ x, x ≠ 0 → B x x ≠ 0) ∧
      (∀ a x y, B (ρ a x) (ρ a y) = B x y) := by
  classical
  let mJ : MeasurableSpace J := borel J
  let bJ : BorelSpace J := ⟨rfl⟩
  let μ : Measure J := Measure.haar
  have hi (x y : V) : Integrable (fun j => inner ℂ (R j x) (R j y)) μ := by
    have hc : Continuous (fun j => inner ℂ (R j x) (R j y)) := by
      apply Continuous.inner
      · exact hR x
      · exact hR y
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_compactSpace
  let B : V → V →ₗ[ℂ] ℂ := fun x =>
    { toFun := fun y => ∫ j : J, inner ℂ (R j x) (R j y) ∂μ
      map_add' := by
        intro y z
        simp only [map_add, inner_add_right]
        exact integral_add (hi x y) (hi x z)
      map_smul' := by
        intro a y
        simp only [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul,
          integral_const_mul] }
  have hb (x y : V) : B x y = ∫ j : J, inner ℂ (R j x) (R j y) ∂μ := rfl
  refine ⟨B, ?_, ?_, ?_⟩
  · intro x y
    rw [hb, hb, ← integral_conj]
    simp only [inner_conj_symm]
  · intro x hx
    let f : J → ℝ := fun j => ‖R j x‖ ^ 2
    have cf : Continuous f := (hR x).norm.pow 2
    have hf : Integrable f μ := by
      apply cf.integrable_of_hasCompactSupport
      apply HasCompactSupport.of_compactSpace
    have hs : IsOpen (Function.support f) := isOpen_ne_fun cf continuous_const
    have hn : (Function.support f).Nonempty := by
      refine ⟨1, ?_⟩
      change ‖R 1 x‖ ^ 2 ≠ 0
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hne x hx))
    have hp : 0 < ∫ j, f j ∂μ :=
      (integral_pos_iff_support_of_nonneg
        (show 0 ≤ f from fun j => sq_nonneg ‖R j x‖) hf).mpr (hs.measure_pos μ hn)
    have he (j : J) : inner ℂ (R j x) (R j x) = (f j : ℂ) := by
      simp [f, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rw [hb]
    simp_rw [he]
    rw [integral_complex_ofReal]
    intro hz
    exact hp.ne' (Complex.ofReal_injective (hz.trans Complex.ofReal_zero.symm))
  · intro a x y
    let f : J → ℂ := fun j => inner ℂ (R j x) (R j y)
    calc
      B (ρ a x) (ρ a y) = ∫ j : J, f (a⁻¹ * j) ∂μ := by
        rw [hb]
        simp only [ht a, f]
      _ = ∫ j : J, f j ∂μ := by rw [integral_mul_left_eq_self]
      _ = B x y := rfl

namespace ExpChart

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [FiniteDimensional ℂ E] (c : ExpChart G E)

private theorem invariant_form [T2Space G] (K : Subgroup G) [CompactSpace K] :
    ∃ B : E → E →ₗ[ℂ] ℂ,
      (∀ x y, B x y = conj (B y x)) ∧
      (∀ x, x ≠ 0 → B x x ≠ 0) ∧
      (∀ a : K, ∀ x y, B (c.Ad (a : G) x) (c.Ad (a : G) y) = B x y) := by
  classical
  let n := Module.finrank ℂ E
  let T : E ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    (Module.finBasis ℂ E).equivFun.trans (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm
  let R : K → E →ₗ[ℂ] EuclideanSpace ℂ (Fin n) := fun a =>
    T.toLinearMap.comp (c.Ad ((a : G)⁻¹)).toLinearMap
  have hT : Continuous T := T.toLinearMap.continuous_of_finiteDimensional
  have hR (x : E) : Continuous (fun a : K => R a x) := by
    have hi : Continuous (fun a : K => (a : G)⁻¹) :=
      continuous_inv.comp continuous_subtype_val
    exact hT.comp ((c.orbit_continuous x).comp hi)
  refine haarForm R hR ?_ (fun a x => c.Ad (a : G) x) ?_
  · intro x hx
    change T (c.Ad ((1 : G)⁻¹) x) ≠ 0
    rw [inv_one, c.Ad_one]
    exact fun h => hx (T.injective (h.trans (map_zero T).symm))
  · intro a b x
    change T (c.Ad ((b : G)⁻¹) (c.Ad (a : G) x)) =
      T (c.Ad (((a : G)⁻¹ * (b : G))⁻¹) x)
    rw [← c.Ad_mul, mul_inv_rev, inv_inv]

/-- Invariance moves exp(tX) across the pairing as exp(-tX).
Differentiating gives skew-Hermitian ad X and hence Hermitian ad(iX). -/
private theorem symmetric_cartan [IsScalarTower ℝ ℂ E]
    (X : E) (B : E → E →ₗ[ℂ] ℂ)
    (hc : ∀ x y, B x y = conj (B y x))
    (hi : ∀ (t : ℝ) (x y : E),
      B (c.Ad (c.exp (t • X)) x) (c.Ad (c.exp (t • X)) y) = B x y) :
    ∀ x y, B (c.ad (Complex.I • X) x) y = B x (c.ad (Complex.I • X) y) := by
  have d (x y Z : E) : HasDerivAt
      (fun t : ℝ => B x (c.Ad (c.exp (t • Z)) y)) (B x (c.ad Z y)) 0 := by
    let L := (B x).toContinuousLinearMap.restrictScalars ℝ
    exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (c.velocity Z y)
  intro x y
  have cancel (t : ℝ) :
      c.Ad (c.exp (t • X)) (c.Ad (c.exp (t • (-X))) x) = x := by
    rw [← c.Ad_mul, smul_neg, ← neg_smul, ← c.exp_add, add_neg_cancel,
      zero_smul, c.exp_zero, c.Ad_one]
  have he (t : ℝ) : B x (c.Ad (c.exp (t • X)) y) =
      conj (B y (c.Ad (c.exp (t • (-X))) x)) := by
    have h := hi t (c.Ad (c.exp (t • (-X))) x) y
    rw [cancel] at h
    exact h.trans (hc _ _)
  have dc : HasDerivAt (fun t : ℝ => conj (B y (c.Ad (c.exp (t • (-X))) x)))
      (conj (B y (c.ad (-X) x))) 0 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (d y x (-X))
  have skew : B x (c.ad X y) = -B (c.ad X x) y := by
    have h := (d x y X).unique
      (dc.congr_of_eventuallyEq (Filter.Eventually.of_forall he))
    rw [c.ad_neg, map_neg, map_neg, ← hc (c.ad X x) y] at h
    exact h
  rw [c.ad_smul, c.ad_smul, hc (Complex.I • c.ad X x) y,
    map_smul, smul_eq_mul, map_mul, Complex.conj_I, ← hc (c.ad X x) y,
    map_smul, smul_eq_mul, skew, neg_mul, mul_neg]

end ExpChart

/-- Finite-dimensional Hermitian spectral theorem in terms of the pairing.
The generalized eigenspaces span by triangularizability over ℂ. Positivity
forces eigenvalues to be real and eliminates every nontrivial Jordan chain. -/
private theorem realSpectrum {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (D : Module.End ℂ V) (B : V → V →ₗ[ℂ] ℂ)
    (hc : ∀ x y, B x y = conj (B y x))
    (hp : ∀ x, x ≠ 0 → B x x ≠ 0)
    (hs : ∀ x y, B (D x) y = B x (D y)) :
    (⨆ r : ℝ, D.eigenspace (r : ℂ)) = ⊤ ∧
    (∀ r : ℝ, Disjoint (D.eigenspace (r : ℂ))
      (⨆ (s : ℝ) (_ : s ≠ r), D.eigenspace (s : ℂ))) ∧
    Set.Finite {r : ℝ | D.eigenspace (r : ℂ) ≠ ⊥} := by
  classical
  have pair {z : ℂ} {x : V} (hx : D x = z • x) (y : V) :
      B x (D y) = conj z * B x y := by
    rw [← hs, hx, hc (z • x) y, map_smul, smul_eq_mul, map_mul, ← hc x y]
  have real_eigen {z : ℂ} {x : V} (hn : x ≠ 0) (hx : D x = z • x) :
      conj z = z := by
    have h := pair hx x
    rw [hx, map_smul, smul_eq_mul] at h
    exact (mul_right_cancel₀ (hp x hn) h).symm
  have collapse (z : ℂ) (n : ℕ) (x : V)
      (hx : ((D - algebraMap ℂ (Module.End ℂ V) z) ^ n) x = 0) :
      D x = z • x := by
    let T : Module.End ℂ V := D - algebraMap ℂ (Module.End ℂ V) z
    have ev (u : V) : T u = D u - z • u := by
      simp [T, Module.algebraMap_end_eq_smul_id]
    have ker (u : V) : T u = 0 ↔ D u = z • u := by
      rw [ev, sub_eq_zero]
    have step (u : V) (h : T (T u) = 0) : T u = 0 := by
      by_contra hn
      have hu := (ker (T u)).mp h
      have hz := real_eigen hn hu
      apply hp (T u) hn
      calc
        B (T u) (T u) = B (T u) (D u - z • u) :=
          congrArg (fun w => B (T u) w) (ev u)
        _ = 0 := by
          rw [map_sub, map_smul, smul_eq_mul, pair hu, hz, sub_self]
    apply (ker x).mp
    change (T ^ n) x = 0 at hx
    induction n generalizing x with
    | zero =>
      rw [pow_zero] at hx
      change x = 0 at hx
      rw [hx, map_zero]
    | succ n ih =>
      rw [pow_succ] at hx
      exact step x (ih (T x) hx)
  refine ⟨?_, ?_, ?_⟩
  · rw [← top_le_iff, ← D.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun z => ?_
    intro x hx
    change x ∈ D.genEigenspace z ⊤ at hx
    rw [D.mem_genEigenspace] at hx
    obtain ⟨n, _, hpow⟩ := hx
    have he := collapse z n x hpow
    by_cases hn : x = 0
    · simp [hn]
    have hz : (z.re : ℂ) = z := by
      have him : -z.im = z.im := by
        simpa only [Complex.conj_im] using congrArg Complex.im (real_eigen hn he)
      apply Complex.ext
      · rfl
      · rw [Complex.ofReal_im]
        linarith
    refine (le_iSup (fun r : ℝ => D.eigenspace (r : ℂ)) z.re) ?_
    rw [Module.End.mem_eigenspace_iff, hz]
    exact he
  · intro r
    rw [Submodule.disjoint_def]
    intro x hx hx'
    rw [Module.End.mem_eigenspace_iff] at hx
    by_contra hn
    have orth : (⨆ (s : ℝ) (_ : s ≠ r), D.eigenspace (s : ℂ)) ≤
        LinearMap.ker (B x) := by
      refine iSup_le fun s => iSup_le fun hsr => ?_
      intro y hy
      rw [Module.End.mem_eigenspace_iff] at hy
      have h := pair hx y
      rw [hy, map_smul, smul_eq_mul, Complex.conj_ofReal] at h
      change B x y = 0
      by_contra hxy
      exact hsr (Complex.ofReal_injective (mul_right_cancel₀ hxy h))
    exact hp x hn (orth hx')
  · have hf : (spectrum ℂ D).Finite := Module.End.finite_spectrum D
    have hpre : Set.Finite ((fun r : ℝ => (r : ℂ)) ⁻¹' spectrum ℂ D) :=
      hf.preimage Complex.ofReal_injective.injOn
    refine hpre.subset ?_
    intro r hr
    change (r : ℂ) ∈ spectrum ℂ D
    rw [← Module.End.hasEigenvalue_iff_mem_spectrum]
    exact hr

/-- Real weight decomposition for a Cartan direction. The first two clauses
express the internal direct sum using spanning and disjointness from the sum
of the other spaces. The third gives finite support. The final clause is the
exponential action on every weight space, including its zero vector.
For the paper take K = Stab_G(ω_Y) and the given compact real form. -/
theorem realWeightDecomposition {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    (c : ExpChart G E) (K : Subgroup G) (hK : IsCompact (K : Set G))
    (A : E) (hA : A ∈ (fun X : E => Complex.I • X) '' c.realLie K) :
    (⨆ r : ℝ, (c.ad A).eigenspace (r : ℂ)) = ⊤ ∧
    (∀ r : ℝ, Disjoint ((c.ad A).eigenspace (r : ℂ))
      (⨆ (s : ℝ) (_ : s ≠ r), (c.ad A).eigenspace (s : ℂ))) ∧
    Set.Finite {r : ℝ | (c.ad A).eigenspace (r : ℂ) ≠ ⊥} ∧
    ∀ (t r : ℝ) (U : E), U ∈ (c.ad A).eigenspace (r : ℂ) →
      c.Ad (c.exp (t • A)) U = Real.exp (t * r) • U := by
  obtain ⟨X, hX, rfl⟩ := hA
  change ∀ t : ℝ, c.exp (t • X) ∈ K at hX
  let compactK : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨B, hc, hp, hi⟩ := c.invariant_form K
  have hs := c.symmetric_cartan X B hc
    (fun t x y => hi ⟨c.exp (t • X), hX t⟩ x y)
  obtain ⟨span, direct, finite⟩ := realSpectrum (c.ad (Complex.I • X)) B hc hp hs
  exact ⟨span, direct, finite,
    fun t r U hU => c.on_weight (Complex.I • X) U t r hU⟩

end NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow

end