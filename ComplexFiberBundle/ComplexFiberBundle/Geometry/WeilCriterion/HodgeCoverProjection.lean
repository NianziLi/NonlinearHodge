import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilCechCriterion
import ComplexFiberBundle.Geometry.WeilCriterion.CurveCoordinateChange
import ComplexFiberBundle.Geometry.WeilCriterion.HodgeCorrection
import ComplexFiberBundle.Geometry.WeilCriterion.HodgeDiscPrimitives

/-! # Hodge projection for the disc cover in the Weil criterion -/

noncomputable section
open TopologicalSpace
open NonlinearHodge.PaperGeometry.Weil

namespace ComplexFiberBundle.Geometry.WeilCriterion

variable {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [CompactSpace S] [T2Space S]
    {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}

/-- The degree-one comparison gives the required decomposition on the
original cover, including the original set of indices. -/
theorem hodgeDiscProjection (e : Remak.CurveFrames O J)
    (cov : ∀ x, ∃ i, x ∈ O i)
    (disc : ∀ i, ∃ R, (e.chart i).target = Metric.ball 0 R)
    (conn : ∀ i j, IsPreconnected ((O i : Set S) ∩ O j)) :
    HodgeProjectionSurjective O := by
  apply withCurveCoordinates e cov
  intro _ _ h₁ h₂ z hz hc
  obtain ⟨u,hu,hc',he⟩ := HodgeCover.germs h₁ h₂ cov z hz hc
  exact HodgeCover.integrate e disc conn z hz u hu hc' he

/-- On a compact Hausdorff curve the geometric cover supplies all the
cover data needed for the Hodge projection in the Weil criterion. -/
theorem hodgeCoverProjection [Fintype ι] (F : CurveCover O J) :
    HodgeProjectionSurjective O :=
  hodgeDiscProjection F.frames F.covers F.discs F.pair

end ComplexFiberBundle.Geometry.WeilCriterion
end