import ComplexFiberBundle.Geometry.HodgeVariation.OpenSmoothFiberLocus
import ComplexFiberBundle.Geometry.HodgeVariation.CenteredSliceSaturation
import ComplexFiberBundle.Geometry.HodgeVariation.CenteredSliceTangent
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedFixedCharts

noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
open DeRhamCharts Marked JointReal Unramified

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l v₁ v₂ v₃ v₄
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

variable (O : FiniteSlices (ambient hg c δ))

/-- Local inputs for the marked atlas. In particular this asks for a
genuine family only in an open neighborhood of each center. -/
structure CenterCharts (N : ComplexBase B) : Prop where
  overlap : O.OverlapHol
  centered : O.Centered
  fixed : FixedCurveCharts hg c δ O
  sections : ChartSections (marked hg c δ O) Sigma.fst N
  tangent : ∀ z : dst hg c δ, ∃ i, O.label i 0 = forget hg c δ z ∧
    Nonempty (FiniteSlices.CenterTangent.{_,_,v₁,_,v₂,v₃,v₄} O i Sigma.fst N)
  localFamilies : O.CenterFamilies (markedFamilies hg c δ N)

theorem marked_base (h : CenterCharts hg c δ O N) (i : O.I) :
    N.plots (O.dom i) (Sigma.fst ∘ O.w i) := by
  have hs := O.center_saturated h.overlap h.centered
    (families_stable F₀ (X := fun _ => S)
      (V := fun _ => (Model.representative δ).Total)
      (fun _ => (Model.representative δ).A) c H e N) h.localFamilies i
  exact descend_base (M := N) (r := markedFamilies hg c δ N) Sigma.fst
    (fun _ _ hv => hv.1) hs

theorem marked_center (h : CenterCharts hg c δ O N) (z : dst hg c δ) :
    ∃ i, O.label i 0 = forget hg c δ z ∧
      Function.Surjective (fderiv ℂ (O.baseExpression i Sigma.fst N) 0) ∧
      (∃ W ∈ 𝓝 (O.center i), InjOn (O.w i) W) ∧
      RegularPoint (Saturated O.maps) (O.label i 0) := by
  obtain ⟨i,he,⟨ti⟩⟩ := h.tangent z
  have hc : z.2.val ∈ coveredAt hg c δ O z.1 := ⟨i,O.center i,he⟩
  have hgood := (fixed_regular hg c δ O h.fixed z.1 hc).mp z.2.property
  refine ⟨i,he,ti.regular O i h.overlap (marked_base hg c δ O h i)
    (Sigma.mk z.1) (object_inj hg c δ z.1) ?_ he.symm hgood⟩
  rw [he]
  exact object_range hg c δ z.1

theorem marked_charts (h : CenterCharts hg c δ O N) :
    MarkedCharts hg c δ N O := by
  have hc (z : dst hg c δ) : ∃ i, O.label i 0 = forget hg c δ z :=
    (h.tangent z).imp fun _ he => he.1
  refine ⟨hc,?_,?_,h.sections,fixed_marked hg c δ O h.fixed hc⟩
  · apply O.open_fiber_locus Sigma.fst N (V := objectsAt hg c δ) Sigma.mk
      (object_inj hg c δ) (object_range hg c δ) h.overlap
    · intro b v hv hr
      exact ⟨⟨b,v,(fixed_regular hg c δ O h.fixed b hv).mpr hr⟩,rfl⟩
    · rintro _ ⟨z,rfl⟩
      obtain ⟨i,he,hs,hi,_⟩ := marked_center hg c δ O h z
      exact ⟨i,he,marked_base hg c δ O h i,hi,hs⟩
  · intro z
    obtain ⟨i,he,_,_,hr⟩ := marked_center hg c δ O h z
    rwa [← he]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
