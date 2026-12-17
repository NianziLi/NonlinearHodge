import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonRestricted

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}


namespace Gluing

variable {I : Type*} {W : I → Type*} (r : ∀ i, Plots (W i))
    (j : ∀ i, W i → D)

/-- The topology tested by the original classifying plots in each
marked open set. Both the plots and the identifications of points are
specified before any comparison with the flat side. -/
abbrev topology : TopologicalSpace D where
  IsOpen V := ∀ i, PlotOpen (r i) (j i ⁻¹' V)
  isOpen_univ := fun _ _ _ _ => isOpen_univ
  isOpen_inter _ _ hv hw := fun i P q hq => (hv i P q hq).inter (hw i P q hq)
  isOpen_sUnion V hV := by
    intro i P q hq
    rw [Set.preimage_sUnion,Set.preimage_iUnion₂]
    exact isOpen_biUnion fun U hU => hV U hU i P q hq

variable (U : I → Set S) (h : ∀ i, W i ≃ Part L A (U i))
    (F : D ≃ SmoothPart L (curveCoordinates A))

theorem onto (i : I) :
    range (fun z => (h i z).val) = {y | y.val.1 ∈ U i} := by
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    exact (h i z).property
  · intro hy
    exact ⟨(h i).symm ⟨y,hy⟩,congrArg Subtype.val ((h i).apply_symm_apply _)⟩

variable (ho : ∀ i, IsOpen (U i)) (hc : ∀ s, ∃ i, s ∈ U i)
    (hs : ∀ i, SmoothInCharts (h i) (r i))
    (hd : ∀ i z, ∃ C : GeometricChart (r i), z ∈ range C.c)
    (he : ∀ i z, F (j i z) = (h i z).val)

include ho hs hd in
theorem localEmbedding (i : I) :
    let _ := familyTopology (r i)
    Topology.IsOpenEmbedding (fun z => (h i z).val) := by
  let _ := familyTopology (r i)
  have hu : IsOpen {y : SmoothPart L (curveCoordinates A) | y.val.1 ∈ U i} :=
    (ho i).preimage (projection_continuous L (curveCoordinates A))
  obtain ⟨e,he⟩ := homeomorphism_in_part (h i) (hs i) (hd i)
  rw [← he]
  exact hu.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

include ho hc hs hd he in
theorem glued :
    let _ := topology r j
    ∃ H : D ≃ₜ SmoothPart L (curveCoordinates A), H.toEquiv = F ∧
      ∀ i, let _ := familyTopology (r i)
        Topology.IsOpenEmbedding (j i) ∧ range (j i) = {x | (F x).val.1 ∈ U i} := by
  let _ := topology r j
  have hj := localEmbedding r U h ho hs hd
  have hf : Continuous F := by
    apply continuous_def.mpr
    intro V hv i
    change PlotOpen (r i) ((F ∘ j i) ⁻¹' V)
    rw [show F ∘ j i = fun z => (h i z).val from funext (he i)]
    let _ := familyTopology (r i)
    exact hv.preimage (hj i).continuous
  have hg : Continuous F.symm := by
    apply continuous_def.mpr
    intro V hv
    have eq : F.symm ⁻¹' V = ⋃ i, (fun z => (h i z).val) '' (j i ⁻¹' V) := by
      ext y
      rw [mem_iUnion]
      constructor
      · intro hy
        obtain ⟨i,hi⟩ := hc y.val.1
        have hr : y ∈ range (fun z => (h i z).val) := by rw [onto];exact hi
        obtain ⟨z,hz⟩ := hr
        refine ⟨i,z,?_,hz⟩
        change j i z ∈ V
        rw [show j i z = F.symm y from F.eq_symm_apply.mpr ((he i z).trans hz)]
        exact hy
      · rintro ⟨i,z,hz,rfl⟩
        change F.symm (h i z).val ∈ V
        rw [← he i z,F.symm_apply_apply]
        exact hz
    rw [eq]
    refine isOpen_iUnion fun i => ?_
    let _ := familyTopology (r i)
    exact (hj i).isOpenMap _ (hv i)
  let H : D ≃ₜ SmoothPart L (curveCoordinates A) := ⟨F,hf,hg⟩
  refine ⟨H,rfl,fun i => ?_⟩
  let _ := familyTopology (r i)
  have hji : H ∘ j i = fun z => (h i z).val := funext (he i)
  refine ⟨Topology.IsOpenEmbedding.of_comp _ H.isOpenEmbedding (hji.symm ▸ hj i),?_⟩
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    change (F (j i z)).val.1 ∈ U i
    rw [he]
    exact (h i z).property
  · intro hx
    have hr : F x ∈ range (fun z => (h i z).val) := by rw [onto];exact hx
    obtain ⟨z,hz⟩ := hr
    exact ⟨z,F.injective ((he i z).trans hz)⟩

end Gluing

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
