import ComplexFiberBundle.Geometry.HodgeVariation.ReductionGroupCoordinate

noncomputable section

open Filter Set Topology
open scoped ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {P E X κ ι κ₀ : Type*} [TopologicalSpace P] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Atlas P E X G ι} {j : CurveAtlas X κ} {D : Charts X (Fin 2 → ℝ) κ₀}
  {J : ι → E → E →L[ℝ] E} {L : Subgroup G} {R : Set P}


namespace ReductionFrames

variable (V : ReductionFrames A j J L R)

omit [IsTopologicalGroup G] [TopologicalSpace G] in
theorem open_domain (i : X) (k : κ) :
    IsOpen ((j.e k).target ∩ (j.e k).symm ⁻¹' V.U i) :=
  (j.e k).continuousOn_symm.isOpen_inter_preimage (j.e k).open_target (V.op i)

omit [IsTopologicalGroup G] [TopologicalSpace G] in
theorem section_continuous (i : X) (k : κ) {z : ℂ}
    (hz : z ∈ (j.e k).target) (hi : (j.e k).symm z ∈ V.U i) :
    ContinuousAt (V.σ i ∘ (j.e k).symm) z :=
  (V.sec i k).2.1.continuousAt ((V.open_domain i k).mem_nhds ⟨hz,hi⟩)

omit [IsTopologicalGroup G] in
/-- Coordinate of a holomorphic section in a smooth principal patch. -/
theorem patch_differentiable (pr : Principal A D H) {x : X} (T : PrincipalPatch A D H x)
    (i : X) (k : κ) {z : ℂ} (hz : z ∈ (j.e k).target) (hi : (j.e k).symm z ∈ V.U i)
    (ht : (j.e k).symm z ∈ T.V) :
    RealGroupAt H (T.ρ ∘ (V.σ i ∘ (j.e k).symm)) z := by
  obtain ⟨a,ha⟩ := A.cover (V.σ i ((j.e k).symm z))
  have hm : A.π (V.σ i ((j.e k).symm z)) ∈ T.V := by
    rw [(V.points pr _ _ hi).2]
    exact ht
  exact T.read_group (s := V.σ i ∘ (j.e k).symm) hm ha (V.section_continuous i k hz hi)
    ((V.sec i k).2.2.2 _ ⟨hz,hi⟩ a ha).1

theorem change_differentiable (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (i l : X) (k : κ) {z : ℂ} (hz : z ∈ (j.e k).target)
    (hi : (j.e k).symm z ∈ V.U i) (hl : (j.e k).symm z ∈ V.U l) :
    RealGroupAt H (fun w => (V.change i l ((j.e k).symm w) : G)) z := by
  obtain ⟨T⟩ := pr.patches ((j.e k).symm z)
  have h₁ := V.patch_differentiable pr T i k hz hi T.mem
  have h₂ := V.patch_differentiable pr T l k hz hl T.mem
  apply ((h₁.inv hc).mul h₂ hc).congr
  filter_upwards [(j.e k).continuousAt_symm hz
    (((V.op i).inter ((V.op l).inter T.op)).mem_nhds ⟨hi,hl,T.mem⟩)] with w hw
  let y := (j.e k).symm w
  have hV : A.π (V.σ i y) ∈ T.V := by
    rw [(V.points pr i y hw.1).2]
    exact hw.2.2
  change (V.change i l y : G) = (T.ρ (V.σ i y))⁻¹ * T.ρ (V.σ l y)
  rw [← V.change_apply pr i l y hw.1 hw.2.1,T.read_action pr _ hV,inv_mul_cancel_left]

end ReductionFrames

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
