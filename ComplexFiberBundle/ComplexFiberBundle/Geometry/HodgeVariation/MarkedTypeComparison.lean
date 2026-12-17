import ComplexFiberBundle.Geometry.HodgeVariation.MarkedBranchComparison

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

local notation "F₀" => (ℂ × Z)

abbrev markedProduct (M : ComplexBase U)
    (O : ∀ δ : Model.Index.{u,v,w} D hg, FiniteSlices (ambient hg c δ)) :
    Plots (Σ δ : Model.Index.{u,v,w} D hg, product hg c φ δ) :=
  sumPlots fun δ T q => M.plots T (fun z => (q z).val.2) ∧
    marked hg c δ (O δ) T (fun z => (q z).val.1)

variable (O : ∀ δ : Model.Index.{u,v,w} D hg, FiniteSlices (ambient hg c δ))

theorem chart_bihol (hφ : ComplexBase.Hol M N φ)
    (hs : ∀ δ : Model.Index.{u,v,w} D hg, RelativeCharts hg c φ a δ M) (h : ∀ δ, MarkedCharts hg c δ N (O δ))
    (hw : ∀ δ, SliceFamilies hg c δ (O δ) N) :
    let J := allEquiv.{u,v,w} (D := D) hg c φ a
    (∀ T q, sourcePlots hg c φ a M T q →
      markedProduct hg c φ M O T (fun t => J (q t))) ∧
    (∀ T q, markedProduct hg c φ M O T q →
      sourcePlots hg c φ a M T (fun t => J.symm (q t))) := by
  have h₁ (δ : Model.Index.{u,v,w} D hg) (T : Parameter) (v : T.Pts → src hg c φ a δ)
      (hv : relative hg c φ a δ M T v) :
      M.plots T (fun z => (branchEquiv hg c φ a δ (v z)).val.2) ∧
      marked hg c δ (O δ) T (fun z => (branchEquiv hg c φ a δ (v z)).val.1) :=
    ⟨(relative_fibration hg c φ a δ (hs δ)).base T v ((saturate_subplots _ _).mpr hv),
      marked_forward hg c φ a δ (O δ) hφ (hs δ) (h δ) (hw δ) T v hv⟩
  exact sumPlots.equiv (branchEquiv hg c φ a) h₁
    (fun δ T q hq => marked_inverse hg c φ a δ (O δ) hφ (h δ) (hw δ) T q hq.2 hq.1)

theorem chart_comparison (hφ : ComplexBase.Hol M N φ)
    (hs : ∀ δ : Model.Index.{u,v,w} D hg, RelativeCharts hg c φ a δ M) (h : ∀ δ, MarkedCharts hg c δ N (O δ))
    (hw : ∀ δ, SliceFamilies hg c δ (O δ) N) :
    (∀ T q, sourcePlots hg c φ a M T q →
      jointPlots hg c (fun δ => (O δ).maps) T (fun t => compare hg c φ a (q t))) ∧
    QuotientHol (sourcePlots hg c φ a M) (jointPlots hg c (fun δ => (O δ).maps))
      (compare hg c φ a) := by
  have hf := combine hg c φ a (M := M) (fun δ => (O δ).maps)
    (fun δ => marked_forward hg c φ a δ (O δ) hφ (hs δ) (h δ) (hw δ))
  exact ⟨hf,quotientHol_of_families _ hf⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
