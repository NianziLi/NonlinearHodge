import NonlinearBKNMorphism.Geometry.HodgeVariation.ReconstructDiskAlgebra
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




variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (D : X →L[ℂ] E) (T : E →L[ℂ] X)

def remainder : X →L[ℂ] X := ContinuousLinearMap.id ℂ X - T.comp D

theorem remainder_apply (x : X) : remainder D T x = x - T (D x) := rfl

theorem finite_kernel (h : IsCompactOperator (remainder D T)) :
    FiniteDimensional ℂ (LinearMap.ker D.toLinearMap) := by
  let N := LinearMap.ker D.toLinearMap
  obtain ⟨B,hB,hsub⟩ := h.image_closedBall_subset_compact 1
  have hc : IsCompact ((Subtype.val : N → X) ⁻¹' B) :=
    D.isClosed_ker.isClosedEmbedding_subtypeVal.isCompact_preimage hB
  refine FiniteDimensional.of_isCompact_closedBall ℂ (c := (0:N)) (by norm_num : (0:ℝ)<1)
    (hc.of_isClosed_subset isClosed_closedBall ?_)
  intro x hx
  have he : D x.val = 0 := x.property
  exact hsub ⟨x.val,mem_closedBall_zero_iff.mpr (mem_closedBall_zero_iff.mp hx),
    by change remainder D T x.val = x.val; rw [remainder_apply,he,map_zero,sub_zero]⟩

variable [CompleteSpace X]

theorem lower_bound (h : IsCompactOperator (remainder D T)) (hi : Function.Injective D) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C * ‖D x‖ := by
  let L := D.prod (T.comp D)
  have hi' : Function.Injective L := fun x y hxy => hi (congrArg Prod.fst hxy)
  have hb (x : X) : ‖x‖ ≤ ‖L x‖ + ‖remainder D T x‖ := by
    change ‖x‖ ≤ ‖(D x,T (D x))‖ + ‖x-T (D x)‖
    rw [Prod.norm_def]
    have hh := norm_add_le (T (D x)) (x-T (D x))
    rw [add_sub_cancel] at hh
    exact hh.trans (add_le_add_left (le_max_right ‖D x‖ _) _)
  obtain ⟨C,hC,h₁⟩ := compact_bound L (remainder D T) h hb hi'
  refine ⟨C * max 1 ‖T‖,by positivity,fun x => (h₁ x).trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  change ‖(D x,T (D x))‖ ≤ _
  rw [Prod.norm_def,max_mul_of_nonneg _ _ (norm_nonneg _),one_mul]
  exact max_le_max le_rfl (T.le_opNorm _)

theorem closed_image (h : IsCompactOperator (remainder D T)) :
    IsClosed (Set.range D) := by
  let N := LinearMap.ker D.toLinearMap
  let _ : FiniteDimensional ℂ N := finite_kernel D T h
  obtain ⟨p,hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional N
  let L := D.prod p
  let R := T.comp (ContinuousLinearMap.fst ℂ E N)
  have hi : Function.Injective L := by
    intro x y he
    have h₁ : D x = D y := congrArg Prod.fst he
    have h₂ : p x = p y := congrArg Prod.snd he
    let z : N := ⟨x-y,by change D (x-y) = 0; rw [map_sub,h₁,sub_self]⟩
    have hz : z = 0 := (hp z).symm.trans
      (show p (x-y) = 0 by rw [map_sub,h₂,sub_self])
    exact sub_eq_zero.mp (congrArg Subtype.val hz)
  obtain ⟨C,hC,hb⟩ := lower_bound L R h hi
  have ha : AntilipschitzWith (⟨C,hC.le⟩ : ℝ≥0) L := L.antilipschitz_of_bound hb
  have he : Set.range D = (fun y => (y,(0:N))) ⁻¹' Set.range L := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨x - (p x).val,Prod.ext ?_ ?_⟩
      · change D (x - (p x).val) = D x
        rw [map_sub,show D (p x).val = 0 from (p x).property,sub_zero]
      · change p (x - (p x).val) = 0
        rw [map_sub,hp,sub_self]
    · rintro ⟨x,hx⟩
      exact ⟨x,congrArg Prod.fst hx⟩
  rw [he]
  exact (ha.isClosedEmbedding L.uniformContinuous).isClosed_range.preimage
    (continuous_id.prodMk continuous_const)

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
