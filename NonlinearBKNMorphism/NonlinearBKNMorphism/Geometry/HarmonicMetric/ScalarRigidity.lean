import NonlinearBKNMorphism.Geometry.HarmonicMetric.ConstantTrace

/-!
# The constant scalar curvature argument in an anticanonical class

Only the trace of the normalized Ricci form is used. The argument
applies to any real (1,1)-form in the specified class.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Potential

open Subfibrations Bochner Coupling.Global
open scoped Manifold Topology ContDiff
set_option maxHeartbeats 750000

variable {Y E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 Y]
  (Ω : TwoForm E Y) (hΩ : Subfibrations.Hermitian (baseComplex E Y) Ω)

theorem tr_self (y : Y) : tr Ω hΩ Ω y = Module.finrank ℂ E := by
  have h (i : Fin (Module.finrank ℂ E)) :
      val Ω y ![unitaryFrame Ω hΩ y i,Complex.I • unitaryFrame Ω hΩ y i] = 1 := by
    simpa only [realFrame,Sum.elim_inl,ite_true] using!
      unitaryFrame_spec Ω hΩ y (.inl i) (.inl i)
  simp only [tr,contraction,h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one]

theorem tr_difference (ρ : TwoForm E Y) (r : ℝ) (y : Y) :
    tr Ω hΩ (Ω - r • ρ) y = Module.finrank ℂ E - r * tr Ω hΩ ρ y := by
  rw [← tr_self Ω hΩ y]
  unfold tr contraction
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => rfl

variable [SecondCountableTopology Y] [T2Space Y] [CompactSpace Y]

theorem proportional {ρ : TwoForm E Y} {q : ℝ} (hc : ClosedTwo Ω)
    (ht : TypeEleven (baseComplex E Y) ρ)
    (hclass : ExactTwo (Ω - q • ρ))
    (htr : ∀ p r, tr Ω hΩ ρ p = tr Ω hΩ ρ r) :
    Ω = q • ρ := by
  apply sub_eq_zero.mp
  apply exact_constant_trace Ω hΩ hc hclass
  · intro y a b
    simp only [Pi.sub_apply,Pi.smul_apply,ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply,hΩ.2.1 y a b,ht y a b]
  · intro p r
    rw [tr_difference,tr_difference,htr p r]

end NonlinearBKNMorphism.Polarized.Potential

