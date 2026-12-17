import ComplexFiberBundle.Geometry.HodgeVariation.CompactFrameChange

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {P E S G ι κ κ₀ η Z : Type*} [TopologicalSpace P] [TopologicalSpace S]
  [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {A : Atlas P E S G ι} {j : CurveAtlas S κ} {D : Charts S (Fin 2 → ℝ) κ₀}
  {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}
  {K : Subgroup G} {R : Set P}

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A smooth choice of compact frame in each holomorphic trivialization
induces an adjoint reduction, with the same dagger in all compact frames. -/
theorem reduction_of_frames (U : FramedAtlas A j H u) (pr : Principal A D H)
    (hg : ComplexSemisimple H e) (hu : fixedPair A H e F u)
    (hr : Isom.Reduction A K R) (c : κ → ℂ → G)
    (hc : ∀ i z, z ∈ (j.e i).target → A.R (c i z) (U.σ i z) ∈ R)
    (hd : ∀ i z, z ∈ (j.e i).target → ProductChart.Into H (c i) z)
    (B : Z ≃ₗ[ℂ] (Z →ₗ[ℂ] ℂ)) (C : Z ≃ₛₗ[starRingEnd ℂ] Z)
    (adj : Z → Z) (hσ : ∀ v, -C v = adj v)
    (hgB : ∀ g u v, B (adjointAt H e g u) (adjointAt H e g v) = B u v)
    (hK : ∀ g ∈ K, ∀ u, C (adjointAt H e g u) = adjointAt H e g (C u)) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    (∀ u v : Z, B u v = B v u) →
    (∀ u v w : Z, B ⁅u,v⁆ w + B v ⁅u,w⁆ = 0) →
    (∀ u, C (C u) = u) →
    (∀ u v : Z, C ⁅u,v⁆ = ⁅C u,C v⁆) →
    (∀ u v, B (C u) (C v) = (starRingEnd ℂ) (B u v)) →
    (∀ u, u ≠ 0 → 0 < (B u (-C u)).re) →
    ∃ r : CompactReduction (U.asAdjoint pr hg),
      let p : HiggsData (U.asAdjoint pr hg) := ⟨U.asHiggs pr hg hu,r⟩
      r.pair = B ∧
      (∀ i z, z ∈ (j.e i).target → ∀ v, r.frame i z v = adjointAt H e (c i z) v) ∧
      (∀ i z, z ∈ (j.e i).target → ∀ g, A.R g (U.σ i z) ∈ R → ∀ v,
        p.dag i z v = adjointAt H e g (adj (adjointAt H e g⁻¹ v))) := by
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  intro hsy had hsq hL hR hp
  let r : CompactReduction (U.asAdjoint pr hg) := {
    pair := B
    symmetric := hsy
    adInvariant := had
    cartan := C
    square := hsq
    cartanLie := hL
    cartanReal := hR
    positive := hp
    frame := fun i z => hg.adjointEquiv (c i z)
    frameSmooth := fun i z hz v l => (smooth_adjoint_frames hg (hd i z hz) v l).1
    inverseSmooth := fun i z hz v l => (smooth_adjoint_frames hg (hd i z hz) v l).2
    frameLie := fun i z _ v w => hg.adjoint_bracket (c i z) v w
    framePair := fun i z _ v w => hgB (c i z) v w
    transitionPair := fun i k x _ _ v w => hgB (U.ratio pr i (U.sectionAt k x)) v w
    compactTransition := by
      intro i k x hi hk v
      have h := hK _ (U.transition_compact pr hr c hc i k x hi hk) v
      rw [hg.adjoint_product,hg.adjoint_product] at h
      exact h }
  refine ⟨r, rfl, fun _ _ _ _ => rfl, ?_⟩
  intro i z hz g hgr v
  have hk := relative_compact pr hr (hc i z hz) hgr
  have hm := hK _ hk (adjointAt H e g⁻¹ v)
  rw [hg.adjoint_product, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (adjointAt H e g) (adjointAt H e g⁻¹), ← hg.adjoint_product,
    mul_inv_cancel,hg.adjoint_unit,ContinuousLinearMap.id_apply] at hm
  change adjointAt H e (c i z) (-C (adjointAt H e (c i z)⁻¹ v)) = _
  rw [hm,← hσ,map_neg,map_neg,← ContinuousLinearMap.comp_apply,← hg.adjoint_product,
    mul_inv_cancel,hg.adjoint_unit,ContinuousLinearMap.id_apply]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
