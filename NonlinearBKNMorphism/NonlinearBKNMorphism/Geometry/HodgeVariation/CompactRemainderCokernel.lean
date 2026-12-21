import NonlinearBKNMorphism.Geometry.HodgeVariation.HolomorphicOverlapParametrix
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

variable [CompleteSpace X]

/-- The composite TD has finite dimensional cokernel. This does
not require any bound on the codimension of the range of D. -/
theorem composite_cokernel (h : IsCompactOperator (remainder D T)) :
    FiniteDimensional ℂ (X ⧸ LinearMap.range (T.comp D).toLinearMap) := by
  let R := LinearMap.range (T.comp D).toLinearMap
  have hc : IsClosed (R : Set X) := closed_image (T.comp D) (ContinuousLinearMap.id ℂ X) h
  let _ : IsClosed (R : Set X) := hc
  obtain ⟨B,hB,hb⟩ := h.image_closedBall_subset_compact 2
  refine FiniteDimensional.of_isCompact_closedBall ℂ (c := (0 : X ⧸ R))
    (by norm_num : (0:ℝ)<1)
    ((hB.image R.mkQL.continuous).of_isClosed_subset isClosed_closedBall ?_)
  intro y hy
  obtain ⟨x,hx,hx'⟩ := QuotientAddGroup.exists_norm_mk_lt
    (S := R.toAddSubgroup) y (by norm_num : (0:ℝ)<1)
  have hxy : R.mkQL x = y := hx
  have hx₂ : ‖x‖ ≤ 2 := by
    have hy' := mem_closedBall_zero_iff.mp hy
    change ‖x‖ < ‖y‖ + 1 at hx'
    linarith
  refine ⟨remainder D T x,hb ⟨x,mem_closedBall_zero_iff.mpr hx₂,rfl⟩,?_⟩
  have hz : R.mkQL (T (D x)) = 0 :=
    (Submodule.Quotient.mk_eq_zero R).mpr ⟨x,rfl⟩
  rw [remainder_apply,map_sub,hz,sub_zero,hxy]

/-- A bounded lift on the range is obtained by restricting the
operator to the kernel of a finite rank projection. -/
theorem lift_range [CompleteSpace E]
    (hk : FiniteDimensional ℂ (LinearMap.ker D.toLinearMap)) (hr : IsClosed (Set.range D)) :
    ∃ A : LinearMap.range D.toLinearMap →L[ℂ] X, ∀ y, D (A y) = y.val := by
  let R := LinearMap.range D.toLinearMap
  let _ : CompleteSpace R := hr.completeSpace_coe
  let N := LinearMap.ker D.toLinearMap
  let _ : FiniteDimensional ℂ N := hk
  obtain ⟨p,hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional N
  let W := LinearMap.ker p.toLinearMap
  let _ : CompleteSpace W := p.isClosed_ker.completeSpace_coe
  let F : W →L[ℂ] R := D.rangeRestrict.comp W.subtypeL
  have hi : Function.Injective F := by
    intro x y he
    have hxy : D x.val = D y.val := congrArg Subtype.val he
    let z : N := ⟨x.val-y.val,by change D (x.val-y.val) = 0; rw [map_sub,hxy,sub_self]⟩
    have hz : z = 0 := (hp z).symm.trans (show p (x.val-y.val) = 0 by
      rw [map_sub,show p x.val = 0 from x.property,show p y.val = 0 from y.property,sub_zero])
    exact Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val hz))
  have hs : Function.Surjective F := by
    rintro ⟨y,x,he⟩
    have hx : D x = y := he
    have h₁ : p (x-(p x).val) = 0 := by rw [map_sub,hp,sub_self]
    refine ⟨⟨_,h₁⟩,Subtype.ext ?_⟩
    change D (x-(p x).val) = y
    rw [map_sub,show D (p x).val = 0 from (p x).property,sub_zero,hx]
  let e : W ≃L[ℂ] R := ContinuousLinearEquiv.ofBijective F
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  refine ⟨W.subtypeL.comp e.symm.toContinuousLinearMap,fun y => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply y)

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
