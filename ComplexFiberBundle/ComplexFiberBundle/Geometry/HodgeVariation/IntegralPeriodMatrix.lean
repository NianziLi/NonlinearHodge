import ComplexFiberBundle.Geometry.HodgeVariation.IntegralColumns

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


variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)

variable {W : Opens S} {k : ℕ}
  (z : ∀ t, t ∈ W → lattice (productsOfCurve family) t ≃ₗ[ℤ] ZVec k)
  (hz : ∀ t (ht : t ∈ W) x, ZReg (productsOfCurve family) t x ↔
    ∀ᶠ y in 𝓝 t, ∀ hy : y ∈ W, z y hy (x y) = z t ht (x t))
  (b : ∀ t, t ∈ W → fiberQuotient hf family t
    ≃ₗ[AnalyticStalk E t] (Fin k → AnalyticStalk E t))
  (hb : IsFrame (quotientReg hf family) W b)

open Classical in
def integralMatrix (t : S) : Matrix (Fin k) (Fin (k+k)) ℂ :=
  fun i j => if ht : t ∈ W then
    analyticValue E t (b t ht (latticeProjection hf family t (intColumn z j t)) i)
  else 0

theorem integralMatrix_col (t : S) (ht : t ∈ W) (j : Fin (k+k)) :
    (fun i => integralMatrix hf family z b t i j) =
      (fun i => analyticValue E t (b t ht (latticeProjection hf family t
        ((z t ht).symm (Pi.basisFun ℤ _ j))) i)) := by
  funext i
  simp only [integralMatrix,dite_eq_left ht,intColumn_mem z ht]

include hz hb in
theorem integralMatrix_hol (s : S) (hs : s ∈ W) (i : Fin k) (j : Fin (k+k)) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ (fun t => integralMatrix hf family z b t i j) s := by
  have h : quotientReg hf family s
      (fun t => latticeProjection hf family t (intColumn z j t)) :=
    ⟨_,coefficient_regular E _ s _ (intColumn_regular z hz hs j),Eventually.of_forall fun _ => rfl⟩
  obtain ⟨a,ha,he⟩ := (hb s hs _).mp h
  apply (eval_O _ (ha i)).2.congr_of_eventuallyEq
  filter_upwards [W.isOpen.eventually_mem hs,he] with t ht e
  change t ∈ W at ht
  simp only [integralMatrix,dite_eq_left ht,e ht i]

theorem integralMatrix_point (t : S) (ht : t ∈ W) (x : holomorphic E (productsOfCurve family) t) :
    (fun i => analyticValue E t (b t ht (Submodule.Quotient.mk x) i)) =
      (integralMatrix hf family z b t).mulVec
        (fun j => analyticValue E t (flatTrivialization E (z t ht) x j)) := by
  let r := (b t ht).toLinearMap.comp
    (LinearMap.ker (analyticToOxLinear E D hf (productsOfCurve family) t)).mkQ
  have e := congrArg r (flat_expansion E (z t ht) x)
  rw [map_sum] at e
  simp only [map_smul] at e
  funext i
  change analyticValue E t (r x i) = _
  rw [e,Finset.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.smul_apply,smul_eq_mul,map_mul,mul_comm]
  change _ = integralMatrix hf family z b t i j * _
  rw [congrFun (integralMatrix_col hf family z b t ht j) i]
  rfl

include hz hb in
theorem integralMatrix_germ (s : S) (hs : s ∈ W) (x : holomorphic E (productsOfCurve family) s) :
    ∀ᶠ t in 𝓝 s, entries (b s hs (Submodule.Quotient.mk x)) t =
      (integralMatrix hf family z b t).mulVec (entries (flatTrivialization E (z s hs) x) t) := by
  obtain ⟨u,hu,rfl⟩ := (good_H E (productsOfCurve family)).full s x
  have h : quotientReg hf family s (fun t => Submodule.Quotient.mk (u t)) :=
    ⟨_,hu,Eventually.of_forall fun _ => rfl⟩
  have h₁ := entries_of_frame hb hs _ h
  have h₂ := entries_of_frame (flatTrivialization_frame E family z hz) hs _ hu
  filter_upwards [h₁,h₂,W.isOpen.eventually_mem hs] with t e₁ e₂ ht
  rw [e₁ ht,e₂ ht]
  exact integralMatrix_point hf family z b t ht (u t)


end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
