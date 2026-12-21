import NonlinearBKNMorphism.Analysis.ChernLu.CurveIntegral

/-!
# The conformal coefficient on the unscaled chart of a complex curve

Its transition law is the one for a density on the coordinate plane.
We also identify its precise normalization in the volume construction.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Curve

open Complex Filter Bochner Coupling.Global Subfibrations MeasureTheory
open scoped Manifold Topology ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ,ℂ) 1 S]
    (Ω : Subfibrations.TwoForm ℂ S) (hΩ : Hermitian (baseComplex ℂ S) Ω)

attribute [local instance] realAtlas
local notation "c" => chartAt ℂ

/-- Squared norm of the holomorphic coordinate vector. -/
def coordinateNorm (i : S) (z : ℂ) : ℝ :=
  ‖unitary Ω hΩ ((c i).symm z) (backD i z 1)‖ ^ 2

theorem coordinateNorm_pos (i : S) {z : ℂ} (hz : z ∈ (c i).target) :
    0 < coordinateNorm Ω hΩ i z := by
  have h := chart_back i ((c i).symm z) ((c i).map_target hz) 1
  rw [(c i).right_inv hz] at h
  have hn : backD i z 1 ≠ 0 := fun he => one_ne_zero (by rw [← h, he, map_zero])
  exact pow_pos (norm_pos_iff.mpr ((unitary Ω hΩ _).map_ne_zero_iff.mpr hn)) _

theorem coordinateNorm_smooth (i : S) {z : ℂ} (hz : z ∈ (c i).target) :
    ContDiffAt ℝ ∞ (coordinateNorm Ω hΩ i) z := by
  have hp := (regularity_plot hΩ.1 (c i).open_target
    (p := (c i).symm) contMDiffOn_chart_symm).1
  have ha := hp.contDiffAt ((c i).open_target.mem_nhds hz)
  have hv := (ContinuousAlternatingMap.apply ℝ ℂ ℝ ![(1 : ℂ),I • (1 : ℂ)]).contDiff.contDiffAt.comp z ha
  apply hv.congr_of_eventuallyEq
  filter_upwards [(c i).open_target.eventually_mem hz] with y hy
  rw [coordinateNorm,unitary_norm]
  change _ = val Ω ((c i).symm y) (D ℂ ℂ (c i).symm y ∘ ![(1 : ℂ),I • (1 : ℂ)])
  congr 1
  funext k
  fin_cases k <;> simp only [Function.comp_apply,backD_real i _ hy]
  · rfl
  · exact (map_smul (backD i y) I (1 : ℂ)).symm

theorem coordinateNorm_change (i j x : S) (hi : x ∈ (c i).source)
    (hj : x ∈ (c j).source) :
    coordinateNorm Ω hΩ i (c i x) =
      ‖deriv (c j ∘ (c i).symm) (c i x)‖ ^ 2 * coordinateNorm Ω hΩ j (c j x) := by
  have hd : fderiv ℂ ((c j) ∘ (c i).symm) (c i x) =
      (chartD j x).comp (backD i (c i x)) := by
    have e := mfderiv_comp (c i x)
      (show MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) (c j) ((c i).symm (c i x)) from
        chart_hol j (by rwa [(c i).left_inv hi])) (symm_hol i ((c i).map_source hi))
    rw [mfderiv_eq_fderiv] at e
    refine e.trans ?_
    change (chartD j ((c i).symm (c i x))).comp (backD i (c i x)) = _
    rw [(c i).left_inv hi]
  let d := deriv (c j ∘ (c i).symm) (c i x)
  have he : d • backD j (c j x) 1 = backD i (c i x) 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
    change backD j (c j x) (fderiv ℂ (c j ∘ (c i).symm) (c i x) 1) = _
    rw [hd, ContinuousLinearMap.comp_apply, backD_chart j x hj]
  rw [coordinateNorm, coordinateNorm, (c i).left_inv hi, (c j).left_inv hj,
    ← he, map_smul, norm_smul, mul_pow]

theorem coordinateNorm_center (x : S) :
    coordinateNorm Ω hΩ x (c x x) = ‖unitary Ω hΩ x 1‖ ^ 2 := by
  have he := backD_chart x x (mem_chart_source ℂ x) 1
  rw [chartD_center] at he
  rw [coordinateNorm, (c x).left_inv (mem_chart_source ℂ x), he]

end NonlinearBKNMorphism.ChernLu.Normal.Curve
