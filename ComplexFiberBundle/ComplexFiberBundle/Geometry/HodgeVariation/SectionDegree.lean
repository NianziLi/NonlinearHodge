import ComplexFiberBundle.Geometry.HodgeVariation.SectionPotential
import ComplexFiberBundle.Geometry.HodgeVariation.FiniteSectionSupport
import ComplexFiberBundle.Geometry.HodgeVariation.CurveDegreeFormula
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedHiggsStability

noncomputable section
open Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature
open DiskParametrix SurfaceMarking OrbitDefect

set_option maxHeartbeats 2400000

/-- A metric of nonnegative mixed log derivative gives nonpositive degree.
Equality forces that real mixed derivative to vanish in every frame. -/
theorem section_degree {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [T2Space X] [CompactSpace X] {ι : Type*} (B : HolLine X ι)
    (hX : ComplexAtlas X) (H : ι → X → ℝ)
    (hs : ∀ i x, x ∈ B.U i → ContDiffAt ℝ ∞ (H i ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))
    (hc : ∀ i j x, x ∈ B.U i → x ∈ B.U j → H j x = H i x + Real.log (‖B.g i j x‖ ^ 2))
    {n : X → ℤ} {f : ι → X → ℂ} (hf : B.Section n f)
    (hk : ∀ i x, x ∈ B.U i → 0 ≤ (lap (H i ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)).re) :
    ∃ d : ℤ, DivisorTotal n d ∧ d ≤ 0 ∧
      (d = 0 → ∀ i x, x ∈ B.U i → (lap (H i ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)).re = 0) := by
  obtain ⟨K,hK⟩ := finite_section_support B hf
  obtain ⟨φ,ψ,hψ⟩ := section_potential B hX H hs hc hf
  have hp (x : X) : 0 ≤ (lap (ψ x) (chartAt ℂ x x)).re := by
    obtain ⟨i,hi⟩ := B.cover x
    rw [(hψ x).2.2 i hi]
    exact hk i x hi
  obtain ⟨hd,he⟩ := degree_nonpos hX K hK φ ψ (fun x => (hψ x).1) (fun x => (hψ x).2.1) hp
  refine ⟨_,⟨K,hK,rfl⟩,hd,?_⟩
  intro h i x hx
  rw [← (hψ x).2.2 i hx]
  exact he h x

end ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature
end
