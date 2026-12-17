import ComplexFiberBundle.Geometry.HodgeVariation.MarkedSliceRegularity
import ComplexFiberBundle.Geometry.HodgeVariation.InvariantSliceNeighborhood

noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
open DeRhamCharts Marked JointReal Unramified

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l
variable {S G Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    (hg : ComplexSemisimple H e) (c : B → ι → OpenPartialHomeomorph S ℂ)
    (φ : U → B) (a : ∀ t, Y t ≃ₜ S)
    {M : ComplexBase U} {N : ComplexBase B}
    (δ : Model.Index.{u,v,w} D hg)

local notation "F₀" => (ℂ × Z)

/-- Restrict the orbit charts to invariant open sets carrying actual
families. Holomorphic compatibility proves that all tests in the
original analytic structure are preserved. -/
theorem centered_atlas (O : FiniteSlices.{l} (ambient hg c δ))
    (h : CenterCharts hg c δ O N) :
    ∃ R : FiniteSlices.{l} (ambient hg c δ),
      MarkedCharts hg c δ N R ∧ SliceFamilies hg c δ R N ∧
      Saturated R.maps = Saturated O.maps := by
  have hr : ParamStable (markedFamilies hg c δ N) :=
    families_stable F₀ (X := fun _ => S)
      (V := fun _ => (Model.representative δ).Total)
      (fun _ => (Model.representative δ).A) c H e N
  obtain ⟨R,hw,hrw,hc,hd⟩ := O.shrink_uniformizers _ hr h.localFamilies
  have hl (i : R.I) : O.maps (R.dom i) (R.w i) := hrw i
  have hd' : O.CenterFamilies R.maps := by
    intro i
    obtain ⟨_,_,h'⟩ := hd i
    exact h'
  have he := O.saturated_shrink h.overlap h.centered R hl hd'
  have ho := marked_charts hg c δ O h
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

variable (O : ∀ δ : Model.Index.{u,v,w} D hg, FiniteSlices.{l} (ambient hg c δ))

theorem centered_all (M : ComplexBase U) (h : ∀ δ, CenterCharts hg c δ (O δ) N) :
    ∃ R : ∀ δ : Model.Index.{u,v,w} D hg, FiniteSlices.{l} (ambient hg c δ),
      (∀ δ, MarkedCharts hg c δ N (R δ)) ∧ (∀ δ, SliceFamilies hg c δ (R δ) N) ∧
      markedProduct hg c φ M R = markedProduct hg c φ M O ∧
      jointPlots hg c (fun δ => (R δ).maps) = jointPlots hg c (fun δ => (O δ).maps) := by
  choose R hc hw he using fun δ => centered_atlas hg c δ (O δ) (h δ)
  refine ⟨R,hc,hw,?_,?_⟩
  · unfold markedProduct
    apply congrArg
    funext δ
    unfold marked
    rw [he δ]
  · unfold jointPlots
    apply congrArg
    funext δ
    rw [he δ]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
