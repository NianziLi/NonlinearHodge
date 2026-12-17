import ComplexFiberBundle.Geometry.HodgeVariation.UniformizerSection
import ComplexFiberBundle.Geometry.HodgeVariation.CenteredAtlasComparison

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

theorem centerCharts_of_submersion (ho : O.OverlapHol) (hc : O.Centered)
    (hf : FixedCurveCharts hg c δ O)
    (ht : ∀ z : dst hg c δ, ∃ i, O.label i 0 = forget hg c δ z ∧
      Nonempty (FiniteSlices.CenterTangent.{_,_,v₁,_,v₂,v₃,v₄} O i Sigma.fst N))
    (hw : O.CenterFamilies (markedFamilies hg c δ N)) : CenterCharts.{u,v,w,v₁,v₂,v₃,v₄} hg c δ O N := by
  have hp (i : O.I) : N.plots (O.dom i) (Sigma.fst ∘ O.w i) := by
    have hs := O.center_saturated ho hc
      (families_stable F₀ (X := fun _ => S)
        (V := fun _ => (Model.representative δ).Total)
        (fun _ => (Model.representative δ).A) c H e N) hw i
    exact descend_base (M := N) (r := markedFamilies hg c δ N) Sigma.fst
      (fun _ _ hv => hv.1) hs
  let V := range (forget hg c δ)
  have hv : PlotOpen O.maps V := by
    apply O.open_fiber_locus Sigma.fst N (V := objectsAt hg c δ) Sigma.mk
      (object_inj hg c δ) (object_range hg c δ) ho
    · intro b v h hg'
      exact ⟨⟨b,v,(fixed_regular hg c δ O hf b h).mpr hg'⟩,rfl⟩
    · rintro _ ⟨z,rfl⟩
      obtain ⟨i,he,⟨ti⟩⟩ := ht z
      have hc' : z.2.val ∈ coveredAt hg c δ O z.1 := ⟨i,O.center i,he⟩
      have hgood := (fixed_regular hg c δ O hf z.1 hc').mp z.2.property
      have hr : ∀ y, y ∈ range (Sigma.mk z.1 : objectsAt hg c δ z.1 → ambient hg c δ)
          ↔ y.1 = (O.label i 0).1 := by rw [he]; exact object_range hg c δ z.1
      obtain ⟨hs,hi,_⟩ := ti.regular O i ho (hp i) _ (object_inj hg c δ z.1) hr he.symm hgood
      exact ⟨i,he,hp i,hi,hs⟩
  refine ⟨ho,hc,hf,?_,ht,hw⟩
  intro z
  obtain ⟨i,he,⟨ti⟩⟩ := ht z
  obtain ⟨W,hW,hw',s,hs,hsV,hsp,hsa⟩ :=
    O.chart_section_at Sigma.fst N i (hp i) ti.hs V hv ⟨z,he.symm⟩
  choose σ hσ using (show ∀ t : W, ∃ z, forget hg c δ z = O.w i (s t) from hsV)
  have hb : (O.label i 0).1 = z.1 := congrArg Sigma.fst he
  have hz : z.1 ∈ W := hb ▸ hw'
  have hs' : s ⟨z.1,hz⟩ = O.center i :=
    (congrArg s (Subtype.ext hb.symm)).trans hs
  refine ⟨W,hW,hz,σ,forget_injective hg c δ ?_,?_,?_⟩
  · rw [hσ,hs']
    exact he
  · exact fun t => (congrArg Sigma.fst (hσ t)).trans (hsp t)
  · intro T a ha
    apply (saturate_subplots O.maps (forget hg c δ)).mpr
    apply Descent.family_map O.stable
    exact ⟨i,s ∘ a,hsa T a ha,funext fun t => hσ (a t)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
