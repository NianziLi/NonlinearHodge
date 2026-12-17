import ComplexFiberBundle.Geometry.HodgeVariation.ModelSliceRegularity
import ComplexFiberBundle.Geometry.HodgeVariation.InvariantSliceNeighborhood

noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.Representatives
open DeRhamCharts Marked JointReal Unramified

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l
variable {S G Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    (hg : ComplexSemisimple H e) (c : B → ι → OpenPartialHomeomorph S ℂ)
    (φ : U → B) (a : ∀ t, Y t ≃ₜ S)
    {M : ComplexBase U} {N : ComplexBase B}
    (P : Model.{u,v,w} D H)

local notation "F₀" => (ℂ × Z)

/-- Restrict the orbit charts to invariant open sets carrying actual
families. Holomorphic compatibility proves that all tests in the
original analytic structure are preserved. -/
theorem centered_atlas (O : FiniteSlices.{l} (ambient hg c P))
    (h : CenterCharts hg c P O N) :
    ∃ R : FiniteSlices.{l} (ambient hg c P),
      MarkedCharts hg c P N R ∧ SliceFamilies hg c P R N ∧
      Saturated R.maps = Saturated O.maps := by
  have hr : ParamStable (markedFamilies hg c P N) :=
    families_stable F₀ (X := fun _ => S)
      (V := fun _ => (onModel hg P).Total)
      (fun _ => (onModel hg P).A) c H e N
  obtain ⟨R,hw,hrw,hc,hd⟩ := O.shrink_uniformizers _ hr h.localFamilies
  have hl (i : R.I) : O.maps (R.dom i) (R.w i) := hrw i
  have hd' : O.CenterFamilies R.maps := by
    intro i
    obtain ⟨_,_,h'⟩ := hd i
    exact h'
  have he := O.saturated_shrink h.overlap h.centered R hl hd'
  have ho := marked_charts hg c P O h
  refine ⟨R,⟨?_,?_,?_,?_,?_⟩,hw,he⟩
  · intro z
    obtain ⟨i,hi⟩ := ho.cover z
    obtain ⟨j,hj⟩ := hc i
    exact ⟨j,hj.trans hi⟩
  · exact fun T q hq => ho.op T q (R.transfer O.stable hl hq)
  · rw [he]
    exact ho.regular
  · unfold marked
    rw [he]
    exact ho.sections
  · unfold marked
    rw [he]
    exact ho.fiber

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.Representatives
end
