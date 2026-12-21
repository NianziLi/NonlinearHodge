import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatGaussianKernel
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open scoped ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The Jacobian of the inverse frame at the frozen point. -/
def weight (A : E → E ≃L[ℝ] E) (y : E) : ℝ :=
  |(A y).symm.toContinuousLinearMap.det|

/-- The heat kernel of the principal part with coefficients frozen at y. -/
def frozen (A : E → E ≃L[ℝ] E) (t : ℝ) (x y : E) : ℝ :=
  weight A y * kernel t ((A y).symm (x-y))

variable {ι : Type*} [Fintype ι]

/-- Error in the heat equation with moving principal symbol and drift. -/
def defect (e : OrthonormalBasis ι ℝ E) (A : E → E ≃L[ℝ] E) (b : E → E)
    (t : ℝ) (x y : E) : ℝ :=
  let u := fun z => frozen A t z y
  deriv (fun s => frozen A s x y) t -
    (∑ i, fderiv ℝ (fderiv ℝ u) x (A x (e i)) (A x (e i))) -
    fderiv ℝ u x (b x)

/-- Regularity in space and time at positive times, with y held fixed. -/
theorem frozen_smooth (A : E → E ≃L[ℝ] E) {t : ℝ} (ht : 0 < t) (x y : E) :
    ContDiffAt ℝ ∞ (fun p : E × ℝ => frozen A p.2 p.1 y) (x,t) := by
  have h : ContDiffAt ℝ ∞ (fun p : E × ℝ => (A y).symm (p.1-y)) (x,t) :=
    (A y).symm.contDiff.contDiffAt.comp _ (contDiffAt_fst.sub contDiffAt_const)
  have hh := (kernel_smooth ht ((A y).symm (x-y))).comp (x,t) (h.prodMk contDiffAt_snd)
  exact contDiffAt_const.mul hh

private lemma kernel_space {t : ℝ} (ht : 0 < t) (r : E) :
    ContDiffAt ℝ ∞ (kernel t) r := by
  have hh := (kernel_smooth ht r).comp r (contDiffAt_id.prodMk (contDiffAt_const (c := t)))
  exact hh

omit [FiniteDimensional ℝ E] in
private lemma frozen_shift (A : E → E ≃L[ℝ] E) (x y : E) :
    HasFDerivAt (fun z => (A y).symm (z-y)) (A y).symm.toContinuousLinearMap x :=
  (A y).symm.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)

theorem frozen_fderiv (A : E → E ≃L[ℝ] E) {t : ℝ} (ht : 0 < t) (x y u : E) :
    fderiv ℝ (fun z => frozen A t z y) x u =
      weight A y * fderiv ℝ (kernel t) ((A y).symm (x-y)) ((A y).symm u) := by
  have hk := (kernel_space ht ((A y).symm (x-y))).differentiableAt (by simp)
  have hd := (hk.hasFDerivAt.comp x (frozen_shift A x y)).const_mul (weight A y)
  exact DFunLike.congr_fun hd.fderiv u

theorem frozen_hessian (A : E → E ≃L[ℝ] E) {t : ℝ} (ht : 0 < t) (x y u v : E) :
    fderiv ℝ (fderiv ℝ (fun z => frozen A t z y)) x u v =
      weight A y * fderiv ℝ (fderiv ℝ (kernel t)) ((A y).symm (x-y))
        ((A y).symm u) ((A y).symm v) := by
  let L := (A y).symm.toContinuousLinearMap
  let T : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := weight A y • L.precomp ℝ
  let φ := fun z => (A y).symm (z-y)
  have he : fderiv ℝ (fun z => frozen A t z y) = T ∘ (fderiv ℝ (kernel t) ∘ φ) := by
    funext z
    exact ContinuousLinearMap.ext (frozen_fderiv A ht z y)
  have hk : ContDiffAt ℝ ∞ (fderiv ℝ (kernel t)) (φ x) :=
    (kernel_space ht (φ x)).fderiv_right (by simp)
  have hp : HasFDerivAt φ L x := frozen_shift A x y
  have hd := T.hasFDerivAt.comp x
    ((hk.differentiableAt (by simp)).hasFDerivAt.comp x hp)
  rw [he,hd.fderiv]
  rfl

theorem frozen_time (e : OrthonormalBasis ι ℝ E) (A : E → E ≃L[ℝ] E)
    {t : ℝ} (ht : 0 < t) (x y : E) :
    HasDerivAt (fun s => frozen A s x y)
      (weight A y * ∑ i, fderiv ℝ (fderiv ℝ (kernel t)) ((A y).symm (x-y)) (e i) (e i)) t :=
  (kernel_heat ht ((A y).symm (x-y)) e).const_mul (weight A y)

/-- The residual only involves the difference between the moving and
frozen frames, together with the drift. No derivative of the frame occurs. -/
theorem defect_formula (e : OrthonormalBasis ι ℝ E) (A : E → E ≃L[ℝ] E)
    (b : E → E) {t : ℝ} (ht : 0 < t) (x y : E) :
    let r := (A y).symm (x-y)
    let v := fun i => (A y).symm (A x (e i))
    let H := fderiv ℝ (fderiv ℝ (kernel t)) r
    defect e A b t x y =
      weight A y * ((∑ i, (H (e i) (e i) - H (v i) (v i))) -
        fderiv ℝ (kernel t) r ((A y).symm (b x))) := by
  dsimp only [defect]
  rw [(frozen_time e A ht x y).deriv, frozen_fderiv A ht]
  simp_rw [frozen_hessian A ht, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]


end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
