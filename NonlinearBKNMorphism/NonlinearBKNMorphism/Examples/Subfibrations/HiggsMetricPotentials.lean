import NonlinearBKNMorphism.Examples.Subfibrations.HiggsCurveDensity

/-!
# Determinant and ratio equations for the two line metrics

Rescale the reference metrics by exp(f + g) and exp(f − g). The determinant
potential f satisfies a Poisson equation and the ratio potential g satisfies
a scalar equation with a nonnegative exponential term.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Filter Complex InnerProductSpace Laplacian Arrow
open scoped Topology ContDiff ComplexConjugate

variable {S ι : Type*} [TopologicalSpace S] {E : Bundle S ι}
    {a b : ι → ℂ → ℂ} {k : Fin 2} {i : ι} {z : ℂ} {f g : S → ℝ}

/-- Smoothness of a global real function in the given holomorphic charts. -/
def SmoothFunction (E : Bundle S ι) (f : S → ℝ) : Prop :=
  ∀ i z, z ∈ (E.e i).target → ContDiffAt ℝ ∞ (f ∘ (E.e i).symm) z

theorem SmoothFunction.add (hf : E.SmoothFunction f) (hg : E.SmoothFunction g) :
    E.SmoothFunction (f + g) := fun i z hz => (hf i z hz).add (hg i z hz)

theorem SmoothFunction.sub (hf : E.SmoothFunction f) (hg : E.SmoothFunction g) :
    E.SmoothFunction (f - g) := fun i z hz => (hf i z hz).sub (hg i z hz)

def rescale (E : Bundle S ι) (a : ι → ℂ → ℂ) (f : S → ℝ) (i : ι) (z : ℂ) :=
  (Real.exp (f ((E.e i).symm z)) : ℂ) * a i z

theorem rescale_re (E : Bundle S ι) (a : ι → ℂ → ℂ) (f : S → ℝ) (i : ι) (z : ℂ) :
    (E.rescale a f i z).re = Real.exp (f ((E.e i).symm z)) * (a i z).re := by
  simp only [rescale,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

theorem Arrow.LineMetric.rescale (ha : LineMetric E k a) (hf : E.SmoothFunction f) :
    LineMetric E k (E.rescale a f) where
  real i z hz := by simp only [Bundle.rescale,map_mul,Complex.conj_ofReal,ha.real _ _ hz]
  positive i z hz := by
    rw [rescale_re]
    exact mul_pos (Real.exp_pos _) (ha.positive _ _ hz)
  smooth i z hz := (ofRealCLM.contDiff.contDiffAt.comp z (hf i z hz).exp).mul (ha.smooth _ _ hz)
  change i j x hi hj := by
    rw [Bundle.rescale,Bundle.rescale,(E.e i).left_inv hi,(E.e j).left_inv hj,
      ha.change _ _ _ hi hj]
    ring

theorem Arrow.LineMetric.curv_rescale (ha : LineMetric E k a) (hf : E.SmoothFunction f)
    (hz : z ∈ (E.e i).target) :
    curv (E.rescale a f) i z = curv a i z - Δ (f ∘ (E.e i).symm) z / 4 := by
  have he : logMetric (E.rescale a f) i =ᶠ[𝓝 z] (f ∘ (E.e i).symm) + logMetric a i := by
    filter_upwards [(E.e i).open_target.mem_nhds hz] with w hw
    rw [logMetric,rescale_re,Real.log_mul (Real.exp_pos _).ne' (ha.positive _ _ hw).ne',
      Real.log_exp]
    rfl
  rw [(ha.rescale hf).curv_eq hz,ha.curv_eq hz,(laplacian_congr_nhds he).eq_of_nhds,
    ((hf i z hz).of_le (m := 2) (by simp)).laplacian_add
      ((ha.log_smooth hz).of_le (by simp))]
  ring

theorem Arrow.LineMetric.curv_complex (ha : LineMetric E k a) (hz : z ∈ (E.e i).target) :
    (curv a i z : ℂ) = curvature (a i) z :=
  Centers.curvature_real (((E.e i).open_target.eventually_mem hz).mono fun w hw =>
    ⟨ha.smooth _ w hw,ha.positive _ w hw,ha.real _ w hw⟩)

variable (u : E.Arrow)

theorem Arrow.weight_rescale (a b : ι → ℂ → ℂ) (f g : S → ℝ) (i : ι) (z : ℂ) :
    u.weight (E.rescale a (f + g)) (E.rescale b (f - g)) i z =
      u.weight a b i z * Real.exp (2 * g ((E.e i).symm z)) := by
  let x := (E.e i).symm z
  have he : Real.exp (f x + g x) = Real.exp (2 * g x) * Real.exp (f x - g x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hn := (Real.exp_pos (f x - g x)).ne'
  simp only [weight,rescale_re,Pi.add_apply,Pi.sub_apply,div_eq_mul_inv,mul_inv_rev]
  calc
    _ = normSq (u.φ i z) * (a i z).re * (b i z).re⁻¹ * Real.exp (2 * g x) *
        (Real.exp (f x - g x) * (Real.exp (f x - g x))⁻¹) := by
      dsimp only [x] at he ⊢
      rw [he]
      ring
    _ = _ := by rw [mul_inv_cancel₀ hn,mul_one]

theorem Arrow.scalar_of_potentials (ha : LineMetric E 0 a) (hb : LineMetric E 1 b)
    (hf : E.SmoothFunction f) (hg : E.SmoothFunction g)
    (ef : ∀ i z, z ∈ (E.e i).target →
      Δ (f ∘ (E.e i).symm) z = 2 * (curv a i z + curv b i z))
    (eg : ∀ i z, z ∈ (E.e i).target →
      Δ (g ∘ (E.e i).symm) z = 2 * (curv a i z - curv b i z) +
        4 * u.weight a b i z * Real.exp (2 * g ((E.e i).symm z))) :
    u.ScalarSolution (E.rescale a (f + g)) (E.rescale b (f - g)) := by
  have hp := ha.rescale (hf.add hg)
  have hm := hb.rescale (hf.sub hg)
  refine ⟨hp,hm,?_⟩
  intro i z hz
  rw [mul_comm (u.adj _ _ _),← u.weight_coeff hp hm hz,← hp.curv_complex hz,← hm.curv_complex hz,
    ha.curv_rescale (hf.add hg) hz,hb.curv_rescale (hf.sub hg) hz,u.weight_rescale]
  have hf' := (hf _ _ hz).of_le (m := 2) (by simp)
  have hg' := (hg _ _ hz).of_le (m := 2) (by simp)
  rw [show (f + g) ∘ (E.e i).symm = f ∘ (E.e i).symm + g ∘ (E.e i).symm from rfl,
    show (f - g) ∘ (E.e i).symm = f ∘ (E.e i).symm - g ∘ (E.e i).symm from rfl,
    hf'.laplacian_add hg',hf'.laplacian_sub hg',ef i z hz,eg i z hz,
    ← Complex.ofReal_add,← Complex.ofReal_sub,Complex.ofReal_eq_zero,Complex.ofReal_eq_zero]
  constructor <;> ring

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle
