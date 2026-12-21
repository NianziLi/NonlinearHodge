import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import NonlinearBKNMorphism.Analysis.Schwarz.CotangentTrace

/-!
# The Gaussian curvature test on a complex curve

In a coordinate rescaled to be unitary at the centre, the metric is
`q(z) |dz|²` with `q(0)=1`. The Gaussian curvature is minus half the
Euclidean Laplacian of `log q` there. Passing to a holomorphic tangent
frame adds the real part of a holomorphic function to the logarithm.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Complex Filter Bochner
open scoped Manifold Topology ContDiff ComplexConjugate
open private dir_diff dir_add dir_germ hol_second
  from NonlinearBKNMorphism.Analysis.ChernLu.NormalMetric

section Log

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {x : V}

private theorem add_second {a b : V → ℝ}
    (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) (v : V) :
    second (fun y => a y + b y) x v = second a x v + second b x v := by
  have he : dir (fun y => a y + b y) v =ᶠ[𝓝 x] fun y => dir a v y + dir b v y := by
    filter_upwards [ha.eventually (by simp),hb.eventually (by simp)] with y hy hz
    exact dir_add (hy.differentiableAt (by simp)) (hz.differentiableAt (by simp)) v
  rw [second, dir_germ he, dir_add (dir_diff ha v) (dir_diff hb v)]
  rfl

private theorem log_plane {q a : V → ℝ} {b : V → ℂ}
    (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℂ 2 b x)
    (h₁ : a x = 1) (h₂ : b x = 1) (h₀ : fderiv ℝ a x = 0)
    (he : ∀ᶠ z in 𝓝 x, q z = a z * ‖b z‖ ^ 2) (v : V) :
    second (Real.log ∘ q) x v + second (Real.log ∘ q) x (I • v) =
      second a x v + second a x (I • v) := by
  have hna : a x ≠ 0 := h₁ ▸ one_ne_zero
  have hnb : b x ≠ 0 := h₂ ▸ one_ne_zero
  let c := fun z => (2 : ℂ) * Complex.log (b z)
  have hh : ContDiffAt ℂ 2 c x := contDiffAt_const.mul
    ((Complex.contDiffAt_log (by rw [h₂]; simp)).comp _ hb)
  have hlog : ContDiffAt ℝ 2 Real.log (a x) := Real.contDiffAt_log.mpr hna
  have hh' := hh.restrict_scalars ℝ
  have eq : Real.log ∘ q =ᶠ[𝓝 x] fun z => (Real.log ∘ a) z + (reCLM ∘ c) z := by
    filter_upwards [he,ha.continuousAt.eventually_ne hna,hb.continuousAt.eventually_ne hnb]
      with z hz ha' hb'
    simp [hz,Real.log_mul ha' (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb')),c,
      Real.log_pow,Complex.log_re]
  have hs (u : V) : second (Real.log ∘ q) x u =
      second a x u + (second c x u).re := by
    have e : dir (Real.log ∘ q) u =ᶠ[𝓝 x]
        dir (fun z => (Real.log ∘ a) z + (reCLM ∘ c) z) u :=
      eq.eventuallyEq_nhds.mono fun z hz => dir_germ hz u
    rw [second, dir_germ e]
    change second (fun z => (Real.log ∘ a) z + (reCLM ∘ c) z) x u = _
    rw [add_second (hlog.comp x ha) (reCLM.contDiff.contDiffAt.comp _ hh'),
      second_stationary hlog ha h₀, second_post _ hh', h₁,
      (Real.hasDerivAt_log one_ne_zero).hasFDerivAt.fderiv]
    simp
  rw [hs,hs,hol_second hh, neg_re]
  ring

end Log

section Curve

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

/-- The squared length of the constant coordinate vector after a
complex linear change of coordinates unitary at the centre. -/
def conformalFactor (s : S) (v z : Model B) : ℝ := ‖rawMap Ω hΩ s z v‖ ^ 2

/-- Gaussian curvature from the local conformal metric in dimension one. -/
def gaussian (s : S) : ℝ :=
  let x := position Ω hΩ s s
  ∑ i : Index B,
    let v := axes B i
    let l := Real.log ∘ conformalFactor Ω hΩ s v;
    -(second l x v + second l x (I • v)) / 2

private theorem factor_plane [Unique (Index B)] (s : S) :
    let e := axes B default
    let x := position Ω hΩ s s
    let l := Real.log ∘ conformalFactor Ω hΩ s e
    (second l x e + second l x (I • e)) / 2 =
      FiberFrame.curvature Ω hΩ (canonicalFiber Ω hΩ) s e e := by
  intro e x l
  let G := canonicalG Ω hΩ s
  let Q := canonicalQ Ω hΩ s
  let j := (innerSL ℂ e).comp (ContinuousLinearMap.apply ℂ (Model B) e)
  let A := reCLM.comp (j.restrictScalars ℝ)
  let a := A ∘ G
  let b := j ∘ Q
  have he : ‖e‖ = 1 := (axes B).norm_eq_one _
  have hG : ContDiffAt ℝ 2 G x := canonicalG_smooth Ω hΩ s
  have ha : ContDiffAt ℝ 2 a x := A.contDiff.contDiffAt.comp x hG
  have hb : ContDiffAt ℂ 2 b x := j.contDiff.contDiffAt.comp x normalGauge_hol
  have he' : j 1 = 1 := by
    change inner ℂ e e = 1
    rw [inner_self_eq_norm_sq_to_K, he]
    simp
  have h₁ : a x = 1 := by
    change (j (canonicalG Ω hΩ s (position Ω hΩ s s))).re = _
    rw [canonicalG_center,he',one_re]
  have h₂ : b x = 1 := by
    change j (normalGauge _ _ _) = _
    rw [normalGauge_center,he']
  have h₀ : fderiv ℝ a x = 0 := by
    exact (A.hasFDerivAt.comp x (canonicalG_jet Ω hΩ s)).fderiv.trans
      (ContinuousLinearMap.comp_zero _)
  have hq : ∀ᶠ z in 𝓝 x, conformalFactor Ω hΩ s e z = a z * ‖b z‖ ^ 2 := by
    filter_upwards [normalized_gram (M := rawMetric Ω hΩ s) (x := x)] with z hz
    have h : Q z e = b z • e := by
      have hx := (axes B).sum_repr (Q z e)
      rw [Fintype.sum_unique,OrthonormalBasis.repr_apply_apply] at hx
      exact hx.symm
    have hg : inner ℂ (G z (Q z e)) (Q z e) = inner ℂ (rawMetric Ω hΩ s z e) e :=
      hz e e
    rw [h, map_smul, inner_smul_right, inner_smul_left, ← mul_assoc,
      Complex.mul_conj, Complex.normSq_eq_norm_sq] at hg
    change _ = inner ℂ (ContinuousLinearMap.adjoint (rawMap Ω hΩ s z)
      (rawMap Ω hΩ s z e)) e at hg
    rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K] at hg
    have hr := congrArg Complex.re hg
    change _ = (inner ℂ e (G z e)).re * _
    have hh : (inner ℂ e (G z e)).re = (inner ℂ (G z e) e).re :=
      inner_re_symm (𝕜 := ℂ) _ _
    rw [hh, mul_comm]
    change (((‖b z‖ ^ 2 : ℝ) : ℂ) * inner ℂ (G z e) e).re =
      ((‖rawMap Ω hΩ s z e‖ : ℂ) ^ 2).re at hr
    rw [← Complex.ofReal_pow, mul_re, ofReal_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hr
    exact hr.symm
  have hl := log_plane ha hb h₁ h₂ h₀ hq e
  rw [← planeOperator_inner]
  change (second (Real.log ∘ conformalFactor Ω hΩ s e) x e +
    second (Real.log ∘ conformalFactor Ω hΩ s e) x (I • e)) / 2 = _
  rw [hl,show a = A ∘ G from rfl, second_post _ hG, second_post _ hG]
  change ((inner ℂ e (second G x e e)).re +
    (inner ℂ e (second G x (I • e) e)).re) / 2 = _
  simp only [planeOperator, _root_.smul_apply, _root_.add_apply,
    inner_smul_right, inner_add_right, ← div_eq_inv_mul, div_ofNat_re, add_re]
  rfl

theorem cotangent_of_gaussian (hn : Module.finrank ℂ B = 1)
    {μ : ℝ} (hg : ∀ s, μ ≤ gaussian Ω hΩ s) : cotangentBound Ω hΩ μ := by
  let _ := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp
    (show Fintype.card (Index B) = 1 by simpa [Index] using hn))
  intro s z
  let i : Index B := default
  have he : (BaseFrame.cotangent Ω hΩ (canonicalBase Ω hΩ) s i i).re = gaussian Ω hΩ s := by
    rw [cotangent_eq_sum, Fintype.sum_unique, neg_re, planeOperator_inner,
      gaussian, Fintype.sum_unique]
    simp only [neg_div]
    exact congrArg Neg.neg (factor_plane Ω hΩ s).symm
  simp only [Fintype.sum_unique]
  change μ * ‖z i‖ ^ 2 ≤ (conj (z i) * (_ * z i)).re
  rw [mul_comm _ (z i), ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
    mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, he, mul_comm]
  exact mul_le_mul_of_nonneg_left (hg s) (sq_nonneg _)

end Curve

end NonlinearBKNMorphism.ChernLu.Normal
