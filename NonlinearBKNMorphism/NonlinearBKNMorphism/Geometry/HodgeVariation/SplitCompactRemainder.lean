import NonlinearBKNMorphism.Geometry.HodgeVariation.CompactRemainderCokernel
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

/-- A left inverse modulo compact maps suffices to split the image.
Lift through the Fredholm composite TD first, then correct the error
in the image of its finite dimensional kernel under D. -/
theorem complemented_image (h : IsCompactOperator (remainder D T)) :
    (LinearMap.range D.toLinearMap).ClosedComplemented := by
  let S := T.comp D
  let R := LinearMap.range S.toLinearMap
  let U := LinearMap.range D.toLinearMap
  let N := LinearMap.ker S.toLinearMap
  have hk : FiniteDimensional ℂ N := finite_kernel S (ContinuousLinearMap.id ℂ X) h
  have hr : IsClosed (R : Set X) := closed_image S (ContinuousLinearMap.id ℂ X) h
  let _ : FiniteDimensional ℂ (X ⧸ R) := composite_cokernel D T h
  obtain ⟨p,hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient hr
  obtain ⟨A,hA⟩ := lift_range S hk hr
  let L : E →L[ℂ] X := A.comp (p.comp T)
  have hL (x : X) : x - L (D x) ∈ N := by
    change S (x - A (p (S x))) = 0
    have he : p (S x) = S.rangeRestrict x := hp (S.rangeRestrict x)
    rw [map_sub,he,hA]
    exact sub_self _
  let _ : FiniteDimensional ℂ N := hk
  let J : N →L[ℂ] E := D.comp N.subtypeL
  let V := LinearMap.range J.toLinearMap
  let _ : FiniteDimensional ℂ V := Module.Finite.range J.toLinearMap
  obtain ⟨q,hq⟩ := Submodule.ClosedComplemented.of_finiteDimensional V
  have hu (y : V) : y.val ∈ U := by
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x.val,hx⟩
  let G : V →L[ℂ] U := V.subtypeL.codRestrict U hu
  let F := D.rangeRestrict.comp L
  let C := q.comp (ContinuousLinearMap.id ℂ E - D.comp L)
  refine ⟨F + G.comp C,?_⟩
  rintro ⟨y,x,hx⟩
  have hy : D x = y := hx
  have he : y - D (L y) ∈ V := by
    subst y
    exact ⟨⟨_,hL x⟩,by change D (x - L (D x)) = D x - D (L (D x)); rw [map_sub]⟩
  have h₁ : q (y - D (L y)) = ⟨_,he⟩ := hq ⟨_,he⟩
  apply Subtype.ext
  change D (L y) + (q (y - D (L y))).val = y
  rw [h₁]
  exact add_sub_cancel _ _

/-- A bounded generalized inverse, hence a bounded genuine left
inverse in the injective case. -/
theorem generalized_inverse [CompleteSpace E] (h : IsCompactOperator (remainder D T)) :
    ∃ A : E →L[ℂ] X, (∀ x, D (A (D x)) = D x) ∧
      (Function.Injective D → Function.LeftInverse A D) := by
  obtain ⟨p,hp⟩ := complemented_image D T h
  obtain ⟨B,hB⟩ := lift_range D (finite_kernel D T h) (closed_image D T h)
  let A := B.comp p
  have h₁ (x : X) : D (A (D x)) = D x := by
    have he : p (D x) = D.rangeRestrict x := hp (D.rangeRestrict x)
    change D (B (p (D x))) = D x
    rw [he,hB]
    rfl
  exact ⟨A,h₁,fun hi x => hi (h₁ x)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
