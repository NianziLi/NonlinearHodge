import NonlinearBKNMorphism.Analysis.ChernLu.NormalMetric
import NonlinearBKNMorphism.Analysis.Schwarz.OmoriYau

/-!
# The local maximum estimate on a complex curve

At a maximum of the squared differential, the trace of the second
derivatives along a complex line is nonpositive. In one complex
dimension the fiber term is a holomorphic sectional curvature.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Anti

open Complex Filter
open scoped Topology
open private line_second from NonlinearBKNMorphism.Analysis.ChernLu.NormalMetric

private theorem second_nonpos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hx : IsLocalMax f x) (X : E) :
    second f x X ≤ 0 := by
  let l := fun t : ℝ => x + t • X
  have h₀ : l 0 = x := by simp [l]
  have hl : ContinuousAt l 0 := by unfold l; fun_prop
  have hc : ContinuousAt f (l 0) := h₀.symm ▸ hf.continuousAt
  have hm : IsLocalMax f (l 0) := h₀.symm ▸ hx
  have hmax := hm.comp_continuous hl
  rw [← line_second hf]
  change deriv (deriv (f ∘ l)) 0 ≤ 0
  by_contra! hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero (hc.comp hl)
  have he : f ∘ l =ᶠ[𝓝 0] fun _ => f (l 0) := by
    filter_upwards [hmax, hmin] with t ht ht' using le_antisymm ht ht'
  have hz := he.deriv.deriv_eq
  simp at hz
  exact hpos.ne' hz

/-- The one-column Chern–Lu estimate at a local maximum in a normal
frame. It uses the bound on the diagonal of the fiber tensor only. -/
theorem max_bound {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype ι] [Unique ι]
    {x : E} (m : Metric ι V x) (X : E) (i : ι) {κ : ℝ} (hk : 0 < κ)
    (hx : IsLocalMax m.size x) (hc : dir m.u X x = m.a i x)
    (hb : -1 ≤ (plane (m.H i i) x X).re)
    (hf : ∀ v, κ * ‖v‖ ^ 4 ≤ fiberTerm m.G (m.u x) v v / 2) :
    m.size x ≤ (2 * κ)⁻¹ := by
  have hi : (default : ι) = i := Subsingleton.elim _ _
  have hn : inner ℂ (m.a i x) (m.a i x) = (↑(‖m.a i x‖ ^ 2) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hm : m.size x = ‖m.a i x‖ ^ 2 := by
    simp only [Metric.size, Fintype.sum_unique, hi, entry, m.value, m.normal.value,
      ContinuousLinearMap.id_apply, one_mul, hn, ofReal_re]
  have ht := m.trace_size X
  simp only [Fintype.sum_unique, hi, hn, mul_re, ofReal_re, ofReal_im, mul_zero,
    sub_zero, hc] at ht
  have hs := second_nonpos m.smooth_size hx
  have htrace : (second m.size x X + second m.size x (I • X)) / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (add_nonpos (hs X) (hs _)) (by norm_num)
  rw [ht] at htrace
  have hl := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖m.a i x‖)
  rw [hm]
  rcases (sq_nonneg ‖m.a i x‖).eq_or_lt with hz | hp
  · rw [← hz]
    positivity
  rw [← one_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [htrace, hl, hf (m.a i x), sq_nonneg ‖dir (m.a i) X x‖]

end NonlinearBKNMorphism.ChernLu.Normal.Anti
