import ComplexFiberBundle.Geometry.Mabuchi.BergmanEvaluation
import ComplexFiberBundle.Geometry.Mabuchi.BergmanRepresentative
import ComplexFiberBundle.Geometry.Mabuchi.BergmanBlockLine

noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman
set_option maxHeartbeats 2400000
variable {n : ℕ} {φ : Coord n → ℝ}

theorem leastMass_attained (hφ : ContDiff ℝ ∞ φ) (hunit : ∃ f, HolUnit φ f) :
    ∃ g, HolUnit φ g ∧ mass φ g = leastMass φ ∧ 0 < leastMass φ :=
  leastMass_attained_aux hφ.continuous hunit
    (fun v _ hg he => hol_mem_bergman hφ hg v he) (bergman_hol hφ)

theorem correction {χ : ℂ → Coord n → ℝ}
    (hs : ∀ z, ContDiffAt ℝ ∞ χ.uncurry (0,z))
    (hp : ∀ (z : Coord n) (a : ℂ) (y : Coord n), 0 ≤ leviT (fun t => χ (t * a) (z + t • y)) 0)
    {f : Coord n → ℂ} (hf : Differentiable ℂ f)
    (hu : MemLp (fun z => dt (fun t => χ t z) 0 * f z) 2 (wVol (χ 0)))
    (hb : Integrable (fun z => leviT (fun t => χ t z) 0 * ‖f z‖ ^ 2) (wVol (χ 0))) :
    ∃ H : Coord n → ℂ, Differentiable ℂ H ∧ MemLp H 2 (wVol (χ 0)) ∧
      (∫ z, ‖H z - dt (fun t => χ t z) 0 * f z‖ ^ 2 -
        leviT (fun t => χ t z) 0 * ‖f z‖ ^ 2 ∂wVol (χ 0)) ≤ 0 := by
  let u := hu.toLp _
  obtain ⟨v,hv,hbound⟩ := block_line_distance hs hp hf hb u hu.coeFn_toLp
  obtain ⟨H,hH,he⟩ := bergman_hol (Levi.smooth_spatial hs) v hv
  have heq : (⇑(v-u)) =ᵐ[wVol (χ 0)] fun z => H z - dt (fun t => χ t z) 0 * f z := by
    filter_upwards [Lp.coeFn_sub v u,he,hu.coeFn_toLp] with z hz hvz huz
    simp only [hz,Pi.sub_apply,hvz,u,huz]
  have hL := (Lp.memLp _).ae_eq heq
  have hi := (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL
  refine ⟨H,hH,(Lp.memLp v).ae_eq he,?_⟩
  rw [integral_sub hi hb,sub_nonpos]
  change mass (χ 0) _ ≤ _
  rw [← mass_ae heq,mass_norm,norm_sub_rev]
  exact hbound

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end