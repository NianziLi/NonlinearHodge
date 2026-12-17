import ComplexFiberBundle.Geometry.Mabuchi.BergmanLiouville
import ComplexFiberBundle.Geometry.Mabuchi.BergmanWeakRegularity
import ComplexFiberBundle.Geometry.Mabuchi.BergmanKernel

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

open scoped InnerProductSpace

variable {φ : Coord n → ℝ}

/-- A smooth compactly supported test has finite weighted norm
without a global growth hypothesis on the potential. -/
theorem compact_weighted_memLp (hφ : ContDiff ℝ ∞ φ) {g : Coord n → ℂ}
    (hg : Continuous g) (hc : HasCompactSupport g) : MemLp g 2 (wVol φ) := by
  apply (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
  have hw := (smooth_weight hφ).continuous
  unfold wVol
  apply (integrable_withDensity_iff hw.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  simp only [ENNReal.toReal_ofReal (weight_pos φ _).le]
  have hs : HasCompactSupport (fun x => ‖g x‖ ^ 2 * weight φ x) :=
    (hc.norm.comp_left (g := fun a : ℝ => a ^ 2) (by simp)).mul_right (f' := weight φ)
  exact ((hg.norm.pow 2).mul hw).integrable_of_hasCompactSupport hs

/-- Orthogonality to the compact Laplacian tests gives the
distributional equation used in weighted local regularity. -/
theorem weak_of_bergman (hφ : ContDiff ℝ ∞ φ) (u : Lp ℂ 2 (wVol φ))
    (hu : u ∈ bergman φ) (g : Coord n → ℂ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    (∫ z, u z * conj (laplacian φ g z) * (weight φ z : ℂ)) = 0 := by
  have ht := compact_weighted_memLp hφ (smooth_laplacian hφ hg).continuous
    (compact_laplacian φ hc)
  have e := (hol_criterion u).mp hu (ht.toLp _) ⟨g,hg,hc,ht.coeFn_toLp⟩
  rw [L2.inner_def] at e
  have hi : (∫ z, u z * conj (laplacian φ g z) ∂wVol φ) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) e
    filter_upwards [ht.coeFn_toLp] with z hz
    rw [hz]
    rfl
  unfold wVol at hi
  rw [integral_withDensity_eq_integral_toReal_smul
    (smooth_weight hφ).continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  simpa only [ENNReal.toReal_ofReal (weight_pos φ _).le,Complex.real_smul,
    mul_comm (weight φ _ : ℂ)] using! hi

/-- Every vector in the orthogonal complement of the Laplacian
tests possesses a globally holomorphic representative. -/
theorem bergman_hol (hφ : ContDiff ℝ ∞ φ) (u : Lp ℂ 2 (wVol φ))
    (hu : u ∈ bergman φ) :
    ∃ f : Coord n → ℂ, Differentiable ℂ f ∧ u =ᵐ[wVol φ] f := by
  obtain ⟨f,hf,he,hl⟩ := weak_regular hφ (Lp.memLp u) (weak_of_bergman hφ u hu)
  have h : u =ᵐ[wVol φ] f :=
    (withDensity_absolutelyContinuous volume _).ae_le he
  have hL : MemLp f 2 (wVol φ) := MemLp.ae_eq h (Lp.memLp u)
  exact ⟨f,laplacian_holomorphic_memLp φ f hφ hf hL hl,h⟩

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
