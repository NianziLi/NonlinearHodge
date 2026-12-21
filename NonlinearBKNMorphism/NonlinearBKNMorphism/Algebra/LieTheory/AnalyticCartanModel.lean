import NonlinearBKNMorphism.Algebra.LieTheory.CentralCompactImaginaryReturn
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexAnalytic

noncomputable section

open Set Filter ChartedSpace
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

namespace ComplexFiberBundle.Algebra.LieGroups.CartanConjugation

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

private theorem analyticInCharts
    {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,E) 1 M] [IsManifold 𝓘(ℂ,F) 1 N]
    {f : M → N} (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,F) f) :
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ⊤ f := by
  let := NormedSpace.restrictScalars ℝ ℂ E
  let := NormedSpace.restrictScalars ℝ ℂ F
  let : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  intro x
  let a := chartAt E x
  let b := chartAt F (f x)
  let W := a.target ∩ a.symm ⁻¹' (f ⁻¹' b.source)
  have ho : IsOpen W := a.isOpen_inter_preimage_symm (b.open_source.preimage hf.continuous)
  have hx : a x ∈ W := by
    refine ⟨a.map_source (mem_chart_source E x), ?_⟩
    change f (a.symm (a x)) ∈ b.source
    rw [a.left_inv (mem_chart_source E x)]
    exact mem_chart_source F (f x)
  have h : DifferentiableOn ℂ (b ∘ f ∘ a.symm) W := by
    intro y hy
    have da := (mdifferentiable_chart (I := 𝓘(ℂ,E)) x).mdifferentiableAt_symm hy.1
    have db := (mdifferentiable_chart (I := 𝓘(ℂ,F)) (f x)).mdifferentiableAt hy.2
    exact (mdifferentiableAt_iff_differentiableAt.mp
      ((db.comp _ (hf (a.symm y))).comp y da)).differentiableWithinAt
  have ha : ContDiffAt ℂ ⊤ (b ∘ f ∘ a.symm) (a x) :=
    (differentiableOn_analyticOnNhd ho h (a x) hx).contDiffAt
  exact contMDiffAt_iff.mpr ⟨(hf x).continuousAt, by
    simpa [a,b,mfld_simps] using ha.contDiffWithinAt (s := range 𝓘(ℂ,E))⟩

/-- In the given complex atlas both coordinate changes and the two group
operations are analytic by the complex Taylor theorem on open chart domains. -/
theorem analyticModel (n : ℕ) (S : Type*) [Group S] [TopologicalSpace S]
    [ChartedSpace (Vec n) S] [IsManifold 𝓘(ℂ,Vec n) ∞ S]
    (hm : HolMul (Vec n) S)
    (hi : MDifferentiable 𝓘(ℂ,Vec n) 𝓘(ℂ,Vec n) (fun s : S => s⁻¹)) :
    IsManifold 𝓘(ℂ,Vec n) ⊤ S ∧ LieGroup 𝓘(ℂ,Vec n) ⊤ S := by
  have atlas : IsManifold 𝓘(ℂ,Vec n) ⊤ S := by
    apply isManifold_of_contDiffOn
    intro a b ha hb
    let e := a.symm.trans b
    have h : e.MDifferentiable 𝓘(ℂ,Vec n) 𝓘(ℂ,Vec n) :=
      (mdifferentiable_of_mem_atlas (I := 𝓘(ℂ,Vec n)) ha).symm.trans
        (mdifferentiable_of_mem_atlas (I := 𝓘(ℂ,Vec n)) hb)
    have h' := differentiableOn_analyticOnNhd e.open_source
      (mdifferentiableOn_iff_differentiableOn.mp h.1)
    simpa only [e, mfld_simps] using h'.contDiffOn e.open_source.uniqueDiffOn
  have hp : IsManifold ((𝓘(ℂ,Vec n)).prod (𝓘(ℂ,Vec n))) 1 (S × S) := inferInstance
  let : ChartedSpace (Vec n × Vec n) (S × S) := prodChartedSpace (Vec n) S (Vec n) S
  let : IsManifold 𝓘(ℂ,Vec n × Vec n) 1 (S × S) := by
    rw [modelWithCornersSelf_prod]
    exact hp
  have hm' : MDifferentiable 𝓘(ℂ,Vec n × Vec n) 𝓘(ℂ,Vec n)
      (fun p : S × S => p.1 * p.2) := by
    rw [modelWithCornersSelf_prod]
    exact hm
  refine ⟨atlas,{contMDiff_mul := ?_, contMDiff_inv := analyticInCharts hi}⟩
  rw [← modelWithCornersSelf_prod]
  exact analyticInCharts hm'

end ComplexFiberBundle.Algebra.LieGroups.CartanConjugation
end
