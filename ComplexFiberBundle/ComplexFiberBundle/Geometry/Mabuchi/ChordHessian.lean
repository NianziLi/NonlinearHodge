import ComplexFiberBundle.Geometry.Mabuchi.NormalizedMabuchiPullback
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def chord (u v : E → ℝ) (q : ℝ × E) : ℝ :=
  (1 - q.1) * u q.2 + q.1 * v q.2

theorem chord_time {u v : E → ℝ} {q : ℝ × E}
    (hu : DifferentiableAt ℝ u q.2) (hv : DifferentiableAt ℝ v q.2) :
    fderiv ℝ (chord u v) q (1,0) = v q.2 - u q.2 := by
  have hs : DifferentiableAt ℝ Prod.snd q := differentiableAt_snd
  have ht : DifferentiableAt ℝ Prod.fst q := differentiableAt_fst
  have h := (((hasFDerivAt_const (1:ℝ) q).sub ht.hasFDerivAt).mul
    (hu.hasFDerivAt.comp q hs.hasFDerivAt)).add
    (ht.hasFDerivAt.mul (hv.hasFDerivAt.comp q hs.hasFDerivAt))
  change fderiv ℝ (((fun _ : ℝ × E => (1:ℝ)) - Prod.fst) * (u ∘ Prod.snd) + Prod.fst * (v ∘ Prod.snd)) q (1,0) = _
  rw [h.fderiv]
  simp [fderiv_fst,fderiv_snd]
  ring

theorem chord_hessian {u v : E → ℝ} {q : ℝ × E}
    (hu : ContDiffAt ℝ ∞ u q.2) (hv : ContDiffAt ℝ ∞ v q.2) (w : ℝ × E) :
    fderiv ℝ (fderiv ℝ (chord u v)) q w (1,0) =
      fderiv ℝ v q.2 w.2 - fderiv ℝ u q.2 w.2 := by
  have hf : ContDiffAt ℝ ∞ (chord u v) q :=
    (contDiffAt_const.sub contDiffAt_fst |>.mul (hu.comp q contDiffAt_snd)).add
      (contDiffAt_fst.mul (hv.comp q contDiffAt_snd))
  have hg : (fun p => fderiv ℝ (chord u v) p (1,0)) =ᶠ[𝓝 q]
      (fun p => v p.2 - u p.2) := by
    have hu1 : ContDiffAt ℝ 1 u q.2 := hu.of_le (by simp)
    have hv1 : ContDiffAt ℝ 1 v q.2 := hv.of_le (by simp)
    have hs : ContinuousAt Prod.snd q := continuousAt_snd
    filter_upwards [hs.eventually (hu1.eventually (by simp)),
      hs.eventually (hv1.eventually (by simp))] with p hp hp'
    exact chord_time (hp.differentiableAt (by simp)) (hp'.differentiableAt (by simp))
  have hfd : DifferentiableAt ℝ (fderiv ℝ (chord u v)) q :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hleft := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const ((1,0) : ℝ × E) q)
  have hs : DifferentiableAt ℝ Prod.snd q := differentiableAt_snd
  have hright := ((hv.differentiableAt (by simp)).hasFDerivAt.comp q hs.hasFDerivAt).sub
    ((hu.differentiableAt (by simp)).hasFDerivAt.comp q hs.hasFDerivAt)
  have he := hleft.unique (hright.congr_of_eventuallyEq hg)
  simpa [fderiv_snd] using congrArg (fun L : (ℝ × E) →L[ℝ] ℝ => L w) he

variable {n : ℕ}

theorem no_mixed_term {u v : Coord n → ℝ} {q : ℝ × Coord n}
    (hu : ContDiffAt ℝ ∞ u q.2) (hv : ContDiffAt ℝ ∞ v q.2)
    (h : ∀ w : Coord n, ∃ C : ℝ, ∀ r : ℝ,
      0 ≤ C + fderiv ℝ (fderiv ℝ (chord u v)) q (r,w) (r,w)) :
    fderiv ℝ v q.2 = fderiv ℝ u q.2 := by
  ext w
  obtain ⟨C,hC⟩ := h w
  have hf : ContDiffAt ℝ ∞ (chord u v) q :=
    (contDiffAt_const.sub contDiffAt_fst |>.mul (hu.comp q contDiffAt_snd)).add
      (contDiffAt_fst.mul (hv.comp q contDiffAt_snd))
  let H := fderiv ℝ (fderiv ℝ (chord u v)) q
  have hsym : H (1,0) (0,w) = H (0,w) (1,0) :=
    hf.isSymmSndFDerivAt (by simp) _ _
  have hz : H (1,0) (1,0) = 0 := by
    simpa using chord_hessian hu hv ((1,0) : ℝ × Coord n)
  have h1 (r : ℝ) : 0 ≤ C + H (0,w) (0,w) + 2 * r * H (0,w) (1,0) := by
    have p : (r,w) = r • ((1,0) : ℝ × Coord n) + (0,w) := by simp [Prod.smul_mk]
    have e : 0 ≤ C + H (r,w) (r,w) := hC r
    rw [p] at e
    simp only [map_add,map_smul,add_apply,
      smul_apply,smul_eq_mul,hz,hsym] at e
    linarith
  have hvu : H (0,w) (1,0) = 0 := by
    by_contra hne
    let r := -(C + H (0,w) (0,w) + 1) / H (0,w) (1,0)
    have hr : r * H (0,w) (1,0) = -(C + H (0,w) (0,w) + 1) := div_mul_cancel₀ _ hne
    have ht := h1 r
    rw [mul_assoc,hr] at ht
    linarith [h1 0]
  have ha := chord_hessian hu hv (0,w)
  exact sub_eq_zero.mp (ha.symm.trans hvu)

end ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison
end
