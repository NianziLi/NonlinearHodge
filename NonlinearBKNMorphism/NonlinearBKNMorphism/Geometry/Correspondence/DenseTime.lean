import NonlinearBKNMorphism.Geometry.Correspondence.CompactFlow

/-!
# Density of the time subgroup in the compact averaging group
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
open Set Filter Topology

variable (G : ReductiveGroup) (v : G.Lie)

def timeInClosure (t : ℝ) : G.flowClosure v :=
  ⟨_,G.realExp_mem_flowClosure v t⟩

theorem time_dense : DenseRange (G.timeInClosure v) := by
  intro k
  apply mem_closure_iff_nhds.mpr
  intro U hU
  rw [nhds_subtype] at hU
  obtain ⟨V,hV,hi⟩ := hU
  have hk : k.val ∈ closure ((G.realExp v).range : Set G.MatrixCarrier) := k.property
  obtain ⟨_,hw,t,rfl⟩ := mem_closure_iff_nhds.mp hk V hV
  exact ⟨G.timeInClosure v t.toAdd,hi hw,t.toAdd,rfl⟩

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
