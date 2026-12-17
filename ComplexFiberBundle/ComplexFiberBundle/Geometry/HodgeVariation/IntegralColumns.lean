import ComplexFiberBundle.Geometry.HodgeVariation.PeriodFrameRegular

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TensorProduct
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
open LocalSheaf Flat Picard
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000


variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  {p : Products f} {n : ℕ} {t : S}

def flatTrivialization (d : lattice p t ≃ₗ[ℤ] (Fin n → ℤ)) :
    holomorphic E p t ≃ₗ[AnalyticStalk E t] (Fin n → AnalyticStalk E t) :=
  (scalarMap E p t).symm.trans (scalarFrame (AnalyticStalk E t) d)

theorem flat_integer (d : lattice p t ≃ₗ[ℤ] (Fin n → ℤ)) (m : lattice p t) :
    flatTrivialization E d (coefficient E p t m) = mapVec ℤ (AnalyticStalk E t) n (d m) := by
  have h := scalarMap_tmul E p t 1 m
  rw [one_smul] at h
  rw [← h,flatTrivialization,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,scalarFrame_one]

theorem flat_integer_entries {k : ℕ} (d : lattice p t ≃ₗ[ℤ] ZVec k) (m : lattice p t) :
    ∀ᶠ y in 𝓝 t, entries (flatTrivialization E d (coefficient E p t m)) y = integerIn k (d m) := by
  have h (i : Fin (k+k)) : ∀ᶠ y in 𝓝 t,
      entries (flatTrivialization E d (coefficient E p t m)) y i = integerIn k (d m) i := by
    apply Germ.coe_eq.mp
    rw [entries_eq,flat_integer]
    change (algebraMap ℤ (AnalyticStalk E t) (d m i)).val =
      Germ.ofFun (l := 𝓝 t) (fun _ => (d m i : ℂ))
    simp only [algebraMap_int_eq]
    rfl
  exact (Filter.eventually_all.mpr h).mono fun _ e => funext e

theorem flat_std (d : lattice p t ≃ₗ[ℤ] (Fin n → ℤ)) (i : Fin n) :
    flatTrivialization E d (coefficient E p t (d.symm (Pi.basisFun ℤ _ i))) =
      Pi.basisFun (AnalyticStalk E t) _ i := by
  rw [flat_integer,LinearEquiv.apply_symm_apply]
  funext j
  by_cases h : j = i <;> simp [mapVec,Pi.basisFun_apply,h]

theorem flat_expansion (d : lattice p t ≃ₗ[ℤ] (Fin n → ℤ)) (u : holomorphic E p t) :
    u = ∑ i, flatTrivialization E d u i •
      coefficient E p t (d.symm (Pi.basisFun ℤ _ i)) := by
  apply (flatTrivialization E d).injective
  simp only [map_sum,map_smul,flat_std,sum_basisVec]

variable {W : Opens S}
  (z : ∀ t : S, t ∈ W → lattice p t ≃ₗ[ℤ] (Fin n → ℤ))
  (hz : ∀ t (ht : t ∈ W) x, ZReg p t x ↔
    ∀ᶠ y in 𝓝 t, ∀ hy : y ∈ W, z y hy (x y) = z t ht (x t))

open Classical in
def intColumn (i : Fin n) (t : S) : lattice p t :=
  if ht : t ∈ W then (z t ht).symm (Pi.basisFun ℤ _ i) else 0

theorem intColumn_mem (ht : t ∈ W) (i : Fin n) :
    intColumn z i t = (z t ht).symm (Pi.basisFun ℤ _ i) := by
  simp only [intColumn,dite_eq_left ht]

include hz in
theorem intColumn_regular (ht : t ∈ W) (i : Fin n) : ZReg p t (intColumn z i) := by
  apply (hz t ht _).mpr
  exact Eventually.of_forall fun y hy => by
    rw [intColumn_mem z ht,intColumn_mem z hy,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]

theorem flatTrivialization_frame (family : SmoothProjectiveCurves f)
    (z : ∀ t : S, t ∈ W → lattice (productsOfCurve family) t ≃ₗ[ℤ] (Fin n → ℤ))
    (hz : ∀ t (ht : t ∈ W) x, ZReg (productsOfCurve family) t x ↔
      ∀ᶠ y in 𝓝 t, ∀ hy : y ∈ W, z y hy (x y) = z t ht (x t)) :
    IsFrame (HReg E (productsOfCurve family)) W (fun t h => flatTrivialization E (z t h)) := by
  apply frame_of_regular (good_H E _) (fun t h => flatTrivialization E (z t h))
  intro s hs a ha
  let u i t := coefficient E (productsOfCurve family) t (intColumn z i t)
  have hu i : HReg E (productsOfCurve family) s (u i) :=
    coefficient_regular E _ s _ (intColumn_regular z hz hs i)
  refine ⟨_,sumRegular family E a ha u hu,Eventually.of_forall ?_⟩
  intro t ht
  simp only [u,map_sum,map_smul,intColumn_mem z ht,flat_std]
  exact sum_basisVec _ _ (fun i => a i t)

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end

