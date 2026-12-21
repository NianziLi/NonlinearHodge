import Mathlib.Analysis.InnerProductSpace.Trace
import NonlinearBKNMorphism.Analysis.ChernLu.NormalSchwarz

/-!
# Cotangent curvature and the trace on tangent vectors

The metric on the dual frame is the inverse of the normal tangent
metric. Its second jet gives the opposite signed curvature. The trace
is taken over the actual unitary axes of the base.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Complex Filter Bochner Schwarz Coupling.Global NonlinearHodge.PaperGeometry Sections
open scoped Manifold Topology ContDiff ComplexConjugate

section SecondJet

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E}

theorem second_eq_d2 {f : E → F} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    second f x v = fderiv ℝ (fderiv ℝ f) x v v := by
  have hd := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  rw [ContinuousLinearMap.comp_zero, zero_add] at h
  exact DFunLike.congr_fun h.fderiv v

theorem second_pre {f : F → G} (A : E →L[ℝ] F)
    (hf : ContDiffAt ℝ 2 f (A x)) (v : E) :
    second (f ∘ A) x v = second f (A x) (A v) := by
  have he : dir (f ∘ A) v =ᶠ[𝓝 x] dir f (A v) ∘ A := by
    filter_upwards [A.continuous.continuousAt.eventually (hf.eventually (by simp))] with y hy
    rw [dir, fderiv_comp _ (hy.differentiableAt (by simp)) (A.differentiable y), A.fderiv]
    rfl
  have hd : DifferentiableAt ℝ (dir f (A v)) (A x) :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  rw [second, dir, he.fderiv_eq, fderiv_comp _ hd (A.differentiable x), A.fderiv]
  rfl

theorem second_post {f : E → F} (A : F →L[ℝ] G) (hf : ContDiffAt ℝ 2 f x) (v : E) :
    second (A ∘ f) x v = A (second f x v) := by
  have he : dir (A ∘ f) v =ᶠ[𝓝 x] A ∘ dir f v := by
    filter_upwards [hf.eventually (by simp)] with y hy
    rw [dir, fderiv_comp _ (A.differentiable _) (hy.differentiableAt (by simp)), A.fderiv]
    rfl
  have hd : DifferentiableAt ℝ (dir f v) x :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  rw [second, dir, he.fderiv_eq, fderiv_comp _ (A.differentiable _) hd, A.fderiv]
  rfl

theorem second_stationary {A : F → G} {f : E → F}
    (hA : ContDiffAt ℝ 2 A (f x)) (hf : ContDiffAt ℝ 2 f x)
    (h₀ : fderiv ℝ f x = 0) (v : E) :
    second (A ∘ f) x v = fderiv ℝ A (f x) (second f x v) := by
  have he : dir (A ∘ f) v =ᶠ[𝓝 x]
      fun y => fderiv ℝ A (f y) (dir f v y) := by
    filter_upwards [hf.continuousAt.eventually (hA.eventually (by simp)),
      hf.eventually (by simp)] with y hy hz
    rw [dir, fderiv_comp _ (hy.differentiableAt (by simp)) (hz.differentiableAt (by simp))]
    rfl
  have ha := (hA.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hb := hf.differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (dir f v) x :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have h := (ha.hasFDerivAt.comp x hb.hasFDerivAt).clm_apply hc.hasFDerivAt
  rw [second, dir, he.fderiv_eq]
  refine (DFunLike.congr_fun h.fderiv v).trans ?_
  simp only [Function.comp_apply, h₀, ContinuousLinearMap.comp_zero,
    _root_.add_apply, ContinuousLinearMap.flip_apply, _root_.zero_apply, add_zero,
    ContinuousLinearMap.comp_apply]
  rfl

end SecondJet

section Dual

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {x : V} {G : V → V →L[ℂ] V}

theorem second_inverse (hg : ContDiffAt ℝ 2 G x) (he : G x = 1)
    (h₀ : fderiv ℝ G x = 0) (v : V) :
    second (Ring.inverse ∘ G) x v = - second G x v := by
  have hi : ContDiffAt ℝ 2 Ring.inverse (G x) := by
    rw [he]
    exact contDiffAt_ringInverse ℝ (1 : (V →L[ℂ] V)ˣ)
  rw [second_stationary hi hg h₀, he]
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (V →L[ℂ] V)ˣ)
  simpa using DFunLike.congr_fun h.fderiv (second G x v)

end Dual

section Axes

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

theorem dual_second (s : S) (j k : Index B) (v : B) :
    second (dualMatrix Ω hΩ s j k) (chartAt B s s) v =
      -coefficient j k (second (canonicalG Ω hΩ s) (position Ω hΩ s s) (unitary Ω hΩ s v)) := by
  let U := (unitary Ω hΩ s).toContinuousLinearMap.restrictScalars ℝ
  let G := canonicalG Ω hΩ s
  let y := position Ω hΩ s s
  have hi : ContDiffAt ℝ 2 (Ring.inverse ∘ G) (U (chartAt B s s)) :=
    inverse_smooth (canonicalG_smooth Ω hΩ s) (canonicalG_center Ω hΩ s)
  change second (coefficient j k ∘ ((Ring.inverse ∘ G) ∘ U)) _ _ = _
  rw [second_post _ (hi.comp _ U.contDiff.contDiffAt), second_pre _ hi]
  change coefficient j k (second (Ring.inverse ∘ G) y _) = _
  rw [second_inverse (canonicalG_smooth Ω hΩ s) (canonicalG_center Ω hΩ s)
    (canonicalG_jet Ω hΩ s).fderiv, map_neg]
  rfl

def planeOperator (s : S) (v : Model B) : Model B →L[ℂ] Model B :=
  (2 : ℂ)⁻¹ • (second (canonicalG Ω hΩ s) (position Ω hΩ s s) v +
    second (canonicalG Ω hΩ s) (position Ω hΩ s s) (I • v))

theorem cotangent_eq_sum (s : S) (j k : Index B) :
    BaseFrame.cotangent Ω hΩ (canonicalBase Ω hΩ) s j k =
      ∑ i, -inner ℂ (axes B k) (planeOperator Ω hΩ s (axes B i) (axes B j)) := by
  apply Finset.sum_congr rfl
  intro i _
  change plane (dualMatrix Ω hΩ s j k) _ _ = _
  rw [plane, dual_second, dual_second, map_smul, unitary_axis]
  simp only [planeOperator, _root_.smul_apply, _root_.add_apply,
    inner_smul_right, inner_add_right]
  change (-inner ℂ (axes B k) _ + -inner ℂ (axes B k) _) / 2 = _
  ring!

theorem planeOperator_inner (s : S) (v b : Model B) :
    (inner ℂ b (planeOperator Ω hΩ s v b)).re =
      FiberFrame.curvature Ω hΩ (canonicalFiber Ω hΩ) s v b := by
  let A := ContinuousLinearMap.restrictScalarsL ℂ (Model B) (Model B) ℝ ℝ
  change _ = fiberTerm (A ∘ canonicalG Ω hΩ s) _ _ _
  rw [fiberTerm, second_post _ (canonicalG_smooth Ω hΩ s),
    second_post _ (canonicalG_smooth Ω hΩ s)]
  simp only [planeOperator, _root_.smul_apply, _root_.add_apply,
    inner_smul_right, inner_add_right, ← div_eq_inv_mul, div_ofNat_re, add_re]
  congr 2 <;> exact (congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) _ _)).symm.trans (conj_re _)


omit [FiniteDimensional ℂ B] in
private theorem inner_coordinates (b : Model B) (T : Model B →L[ℂ] Model B) :
    (∑ j, (conj (inner ℂ b (axes B j)) *
      ∑ k, -inner ℂ (axes B k) (T (axes B j)) * inner ℂ b (axes B k)).re) =
      -(inner ℂ b (T b)).re := by
  have hk (j : Index B) :
      (∑ k, -inner ℂ (axes B k) (T (axes B j)) * inner ℂ b (axes B k)) =
        -inner ℂ b (T (axes B j)) := by
    simp only [neg_mul, Finset.sum_neg_distrib]
    rw [← (axes B).sum_inner_mul_inner b (T (axes B j))]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ => mul_comm _ _)
  simp only [hk, inner_conj_symm, mul_neg, neg_re, Finset.sum_neg_distrib]
  have ht := congrArg (fun v => inner ℂ b (T v)) ((axes B).sum_repr b)
  simp only [map_sum, map_smul, inner_sum, inner_smul_right,
    OrthonormalBasis.repr_apply_apply] at ht
  rw [← re_sum, ht]

theorem cotangent_trace {μ : ℝ} (hb : cotangentBound Ω hΩ μ) (s : S) (b : Model B) :
    (∑ i, FiberFrame.curvature Ω hΩ (canonicalFiber Ω hΩ) s (axes B i) b) ≤
      -μ * ‖b‖ ^ 2 := by
  have h := hb s (fun j => inner ℂ b (axes B j))
  rw [(axes B).sum_sq_norm_inner_left] at h
  simp only [cotangent_eq_sum, Finset.sum_mul] at h
  have h' : μ * ‖b‖ ^ 2 ≤
      ∑ i, ∑ j, (conj (inner ℂ b (axes B j)) * ∑ k,
        -inner ℂ (axes B k) (planeOperator Ω hΩ s (axes B i) (axes B j)) *
        inner ℂ b (axes B k)).re := by
    refine h.trans_eq ?_
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm, Finset.mul_sum, re_sum]
  simp only [inner_coordinates, planeOperator_inner, Finset.sum_neg_distrib] at h'
  rw [neg_mul]
  exact le_neg.mpr h'

variable {ι : Type*} [Fintype ι]

theorem trace_invariant (s : S) (e : OrthonormalBasis ι ℂ (Model B)) (b : Model B) :
    (∑ i, FiberFrame.curvature Ω hΩ (canonicalFiber Ω hΩ) s b (e i)) =
      (LinearMap.trace ℂ (Model B) (planeOperator Ω hΩ s b).toLinearMap).re := by
  rw [LinearMap.trace_eq_sum_inner _ e, re_sum]
  simp only [ContinuousLinearMap.coe_coe, planeOperator_inner]

theorem cotangent_unitary {μ : ℝ} (hb : cotangentBound Ω hΩ μ)
    (hd : Subfibrations.ClosedTwo Ω)
    (s : S) (e : OrthonormalBasis ι ℂ (Model B)) (b : Model B) :
    (∑ i, FiberFrame.curvature Ω hΩ (canonicalFiber Ω hΩ) s (e i) b) ≤
      -μ * ‖b‖ ^ 2 := by
  have hs (v : Model B) :
      FiberFrame.curvature Ω hΩ (canonicalFiber Ω hΩ) s v b =
      FiberFrame.curvature Ω hΩ (canonicalFiber Ω hΩ) s b v := by
    rw [curvature_identity Ω hΩ hd, curvature_identity Ω hΩ hd, KahlerTensor.symm]
  refine le_trans (le_of_eq ?_) (cotangent_trace Ω hΩ hb s b)
  simp only [hs, trace_invariant]

theorem cotangent_scaled {μ : ℝ} (hb : cotangentBound Ω hΩ μ)
    (hd : Subfibrations.ClosedTwo Ω)
    (s : S) (e : OrthonormalBasis ι ℂ (Model B)) (b : Model B) (t : ℝ) :
    (∑ i, FiberFrame.curvature Ω hΩ (canonicalFiber Ω hΩ) s ((t : ℂ) • e i) b) ≤
      t ^ 2 * (-μ * ‖b‖ ^ 2) := by
  have hs (v : Model B) :
      FiberFrame.curvature Ω hΩ (canonicalFiber Ω hΩ) s ((t : ℂ) • v) b =
        t ^ 2 * FiberFrame.curvature Ω hΩ (canonicalFiber Ω hΩ) s v b := by
    rw [curvature_identity Ω hΩ hd, curvature_identity Ω hΩ hd]
    simp only [KahlerTensor.K, KahlerTensor.mul₁, KahlerTensor.mul₂, conj_ofReal,
      mul_re, ofReal_re, ofReal_im]
    ring
  simp only [hs, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (cotangent_unitary Ω hΩ hb hd s e b) (sq_nonneg t)

end Axes

end NonlinearBKNMorphism.ChernLu.Normal
