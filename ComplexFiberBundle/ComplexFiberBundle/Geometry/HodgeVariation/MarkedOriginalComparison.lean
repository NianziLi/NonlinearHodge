import ComplexFiberBundle.Geometry.HodgeVariation.MarkedTypeComparison
import ComplexFiberBundle.Geometry.HodgeVariation.RechartedAllModels

noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
open DeRhamCharts Marked JointReal

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l
variable {S G Z κ η ι μ : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    (hg : ComplexSemisimple H e) (c : B → ι → OpenPartialHomeomorph S ℂ)
    (φ : U → B) (a : ∀ t, Y t ≃ₜ S)
    {M : ComplexBase U} {N : ComplexBase B}
    (d : ∀ t, μ → OpenPartialHomeomorph (Y t) ℂ)
    (h : Rechart.Change (X := Y) M d (fun t => markedCurveCharts (a t) (c (φ t))))
    (O : ∀ δ : Model.Index.{u,v,w} D hg, FiniteSlices.{l} (ambient hg c δ))

/-- Descent for the pulled-back families agrees with the fiber product
of the marked quotient charts with the parameter base. -/
theorem markedProduct_eq_descended (hφ : ComplexBase.Hol M N φ)
    (hs : ∀ δ : Model.Index.{u,v,w} D hg, RelativeCharts hg c φ a δ M)
    (hO : ∀ δ, MarkedCharts hg c δ N (O δ)) (hw : ∀ δ, SliceFamilies hg c δ (O δ) N) :
    markedProduct hg c φ M O = descendedPlots.{u,v,w} (D := D) hg c φ M N := by
  obtain ⟨hf,hi⟩ := chart_bihol hg c φ a O hφ hs hO hw
  obtain ⟨hf',hi'⟩ := descend_all_types.{u,v,w} (D := D) hg c φ a hφ
  funext T q
  apply propext
  constructor
  · intro hq
    simpa only [Equiv.apply_symm_apply] using hf' T _ (hi T q hq)
  · intro hq
    simpa only [Equiv.apply_symm_apply] using hf T _ (hi' T q hq)

/-- The actual recharting and marked pullback identify all smooth
types with the marked fiber product over the original family base. -/
theorem original_chart_bihol (hφ : ComplexBase.Hol M N φ)
    (hs : ∀ δ : Model.Index.{u,v,w} D hg, RelativeCharts hg c φ a δ M)
    (hO : ∀ δ, MarkedCharts hg c δ N (O δ)) (hw : ∀ δ, SliceFamilies hg c δ (O δ) N) :
    let J := namedPullback.{u,v,w} (D := D) hg c φ a d h
    let b := compare hg c φ a ∘ rechartAll.{u,v,w} (D := D) hg c φ a d h
    (∀ x, (J x).1 = x.1 ∧ (J x).2.val.2 = x.2.1 ∧
      (J x).2.val.1.1 = φ x.2.1 ∧ b x = ⟨x.1,(J x).2.val.1⟩) ∧
    (∀ δ : Model.Index.{u,v,w} D hg, PlotOpen (originalPlots hg a d M) {x | x.1 = δ} ∧
      PlotOpen (jointPlots hg c (fun δ => (O δ).maps)) {x | x.1 = δ} ∧
      PlotOpen (markedProduct hg c φ M O) {x | x.1 = δ}) ∧
    (∀ T q, originalPlots hg a d M T q → markedProduct hg c φ M O T (fun z => J (q z))) ∧
    (∀ T q, markedProduct hg c φ M O T q → originalPlots hg a d M T (fun z => J.symm (q z))) ∧
    (∀ T q, originalPlots hg a d M T q →
      jointPlots hg c (fun δ => (O δ).maps) T (fun z => b (q z))) ∧
    QuotientHol (originalPlots hg a d M) (jointPlots hg c (fun δ => (O δ).maps)) b := by
  intro J b
  obtain ⟨hr,hr'⟩ := rechartAll_plots.{u,v,w} (D := D) hg c φ a d h
  obtain ⟨hf,hi⟩ := chart_bihol hg c φ a O hφ hs hO hw
  obtain ⟨hb,_⟩ := chart_comparison hg c φ a O hφ hs hO hw
  have hc : ∀ T q, originalPlots hg a d M T q →
      jointPlots hg c (fun δ => (O δ).maps) T (fun z => b (q z)) :=
    fun T q hq => hb T _ (hr T q hq)
  exact ⟨fun _ => ⟨rfl,rfl,rfl,rfl⟩,
    fun _ => ⟨sumPlots.component_open _,sumPlots.component_open _,sumPlots.component_open _⟩,
    fun T q hq => hf T _ (hr T q hq),fun T q hq => hr' T _ (hi T q hq),
    hc,quotientHol_of_families _ hc⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
