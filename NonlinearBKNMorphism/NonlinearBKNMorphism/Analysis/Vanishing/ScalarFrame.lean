import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume

/-!
# A pointwise scalar estimate in a unitary frame

The real Hilbert–Schmidt sum contains both a unitary frame and its
rotation. This bounds evaluation of a real-linear complex-valued map
without requiring the map to be complex linear.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Scalar

open Bochner Finset
open scoped Manifold ContDiff

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
  [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

/-- Cauchy–Schwarz in the real orthonormal frame of the base metric. -/
theorem norm_sq_le (Ω : Subfibrations.TwoForm B S)
    (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (s : S) (L : B →L[ℝ] ℂ) (v : B) :
    ‖L v‖ ^ 2 ≤ (baseMetric Ω hΩ).form s v v *
      ∑ i, (‖L (unitaryFrame Ω hΩ s i)‖ ^ 2 +
        ‖L (Complex.I • unitaryFrame Ω hΩ s i)‖ ^ 2) := by
  let e := unitaryFrame Ω hΩ s
  let g := (baseMetric Ω hΩ).form s
  have he (i j) : g (realFrame e i) (realFrame e j) = if i = j then 1 else 0 :=
    unitaryFrame_spec Ω hΩ s i j
  have hv := unitary_expansion e g he v
  have hs : ∑ i, ‖g v (realFrame e i)‖ ^ 2 = g v v := by
    simpa only [map_sum, map_smul, smul_eq_mul, Real.norm_eq_abs, sq_abs, ← sq]
      using congrArg (g v) hv
  have hl := norm_sum_le univ (fun i => L (g v (realFrame e i) • realFrame e i))
  rw [← map_sum, hv] at hl
  simp only [map_smul, norm_smul] at hl
  refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans ?_
  refine (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖g v (realFrame e i)‖)
    (fun i => ‖L (realFrame e i)‖)).trans ?_
  rw [hs, Fintype.sum_sum_type, sum_add_distrib]
  exact le_rfl

end NonlinearBKNMorphism.Vanishing.Scalar

