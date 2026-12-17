import ComplexFiberBundle.Geometry.HodgeVariation.OriginalBranchBihol

noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
open DeRhamCharts Marked JointReal Unramified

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

local notation "F₀" => (ℂ × Z)

variable (O : ∀ δ : Model.Index.{u,v,w} D hg, FiniteSlices.{l} (ambient hg c δ))

/-- Holomorphy on each type, on their disjoint union and on each
fixed curve. The union map is the marked curve pullback in the
original curve atlas and covers the given classifying map. -/
def CenteredPullback (N : ComplexBase B)
    (h : Rechart.Change (X := Y) M d (fun t => markedCurveCharts (a t) (c (φ t)))) :
    Prop :=
  let J := namedPullback.{u,v,w} (D := D) hg c φ a d h
  let b := compare hg c φ a ∘ rechartAll.{u,v,w} (D := D) hg c φ a d h
  (∀ δ, OriginalBranchComparison hg c φ a d δ (O δ) h) ∧
  (∀ t : U, ∀ P : Model.{u,v,w} (markedSurface (a t) D) H,
    ∃! δ : Model.Index.{u,v,w} D hg, SmoothIsom P.A (moved hg a δ t).A) ∧
  markedProduct hg c φ M O = descendedPlots.{u,v,w} (D := D) hg c φ M N ∧
  (∀ x, (J x).1 = x.1 ∧ (J x).2.val.2 = x.2.1 ∧
    (J x).2.val.1.1 = φ x.2.1 ∧ b x = ⟨x.1,(J x).2.val.1⟩) ∧
  (∀ δ : Model.Index.{u,v,w} D hg, PlotOpen (originalPlots hg a d M) {x | x.1 = δ} ∧
    PlotOpen (jointPlots hg c (fun δ => (O δ).maps)) {x | x.1 = δ} ∧
    PlotOpen (markedProduct hg c φ M O) {x | x.1 = δ}) ∧
  (∀ T q, originalPlots hg a d M T q → markedProduct hg c φ M O T (fun z => J (q z))) ∧
  (∀ T q, markedProduct hg c φ M O T q → originalPlots hg a d M T (fun z => J.symm (q z))) ∧
  (∀ T q, originalPlots hg a d M T q →
    jointPlots hg c (fun δ => (O δ).maps) T (fun z => b (q z))) ∧
  QuotientHol (originalPlots hg a d M) (jointPlots hg c (fun δ => (O δ).maps)) b

theorem original_centered_bihol (hφ : ComplexBase.Hol M N φ)
    (hs : ∀ δ : Model.Index.{u,v,w} D hg, OriginalFibration hg a d δ M)
    (hO : ∀ δ, CenterCharts hg c δ (O δ) N)
    (h : Rechart.Change (X := Y) M d (fun t => markedCurveCharts (a t) (c (φ t)))) :
    CenteredPullback hg c φ a d O N h := by
  unfold CenteredPullback
  intro J b
  obtain ⟨R,hr,hw,ep,ej⟩ := centered_all hg c φ O M hO
  have hu := fun δ => original_relative hg c φ a d δ (hs δ) h
  have hp := markedProduct_eq_descended hg c φ a R hφ hu hr hw
  have hb := original_chart_bihol hg c φ a d h R hφ hu hr hw
  rw [ep,ej] at hb
  exact ⟨fun δ => original_branch_bihol hg c φ a d δ (O δ) hφ (hs δ) (hO δ) h,
    all_labels hg a,ep.symm.trans hp,hb⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
