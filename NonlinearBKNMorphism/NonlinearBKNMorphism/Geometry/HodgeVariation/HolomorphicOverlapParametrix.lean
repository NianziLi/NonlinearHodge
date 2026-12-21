import NonlinearBKNMorphism.Geometry.HodgeVariation.CompactRemainderEstimate
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Geometry.PeriodMaps.MovingCechOperator

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix


open scoped NNReal


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]




variable {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [FiniteDimensional ℂ B] [Fintype ι] {J : ι → Type*} [∀ i, Fintype (J i)]

/-- A finite system of holomorphic overlap equations in disk algebras
with auxiliary finite dimensional variables. On each source disk the
local rows recover the unknown up to a compact error. -/
theorem overlap_estimate
    (P : ∀ i, J i → Piece E)
    (hu : ∀ i z, z ∈ Disk → ∑ j, (P i j).χ z = 1)
    (D K : Unknown ι B →L[ℂ] E)
    (hc : IsCompactOperator K)
    (he : ∀ (u : Unknown ι B) i j z, z ∈ Disk → z ∈ tsupport (P i j).χ →
      (P i j).data z (D u + K u) = eval z (u.1 i)) :
    (∃ T : E →L[ℂ] Unknown ι B, IsCompactOperator (remainder D T)) ∧
    FiniteDimensional ℂ (LinearMap.ker D.toLinearMap) ∧ IsClosed (Set.range D) ∧
    (Function.Injective D → ∃ C : ℝ, 0 < C ∧ ∀ u, ‖u‖ ≤ C * ‖D u‖) := by
  choose Q hQ using fun i => reconstruct (P i) (hu i)
  let R := ContinuousLinearMap.pi Q
  let T : E →L[ℂ] Unknown ι B := (ContinuousLinearMap.inl ℂ (ι → DiskAlgebra) B).comp R
  let V : Unknown ι B →L[ℂ] B := ContinuousLinearMap.snd ℂ _ _
  let W : B →L[ℂ] Unknown ι B := ContinuousLinearMap.inr ℂ _ _
  have hR (u : Unknown ι B) : R (D u + K u) = u.1 := by
    funext i
    exact hQ i _ _ (he u i)
  have ht (u : Unknown ι B) : T (D u) + T (K u) + W (V u) = u := by
    rw [← map_add]
    change (R (D u + K u), (0:B)) + (0,u.2) = u
    rw [hR]
    simp
  have hr : IsCompactOperator (remainder D T) := by
    have ha : (remainder D T : Unknown ι B → Unknown ι B) = (T ∘ K) + (W ∘ V) := by
      funext u
      change u - T (D u) = T (K u) + W (V u)
      rw [sub_eq_iff_eq_add]
      exact (ht u).symm.trans (by abel)
    rw [ha]
    let _ : ProperSpace B := FiniteDimensional.proper ℂ B
    exact (hc.clm_comp T).add (((isCompactOperator_id (E := B)).comp_clm V).clm_comp W)
  exact ⟨⟨T,hr⟩,finite_kernel D T hr,closed_image D T hr,lower_bound D T hr⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
