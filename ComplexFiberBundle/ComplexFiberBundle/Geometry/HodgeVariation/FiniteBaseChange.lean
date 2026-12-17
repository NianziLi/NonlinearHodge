import ComplexFiberBundle.Geometry.HodgeVariation.FiniteFamilyDomination
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedSmoothCharts
import ComplexFiberBundle.Geometry.HodgeVariation.PullbackDescentCriterion

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
open DeRhamCharts Marked

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w
variable {S G Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {Y : U → Type*} [∀ t, TopologicalSpace (Y t)]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    (hg : ComplexSemisimple H e) (c : B → ι → OpenPartialHomeomorph S ℂ)
    (φ : U → B) (a : ∀ t, Y t ≃ₜ S)
    {M : ComplexBase U} {N : ComplexBase B}

local notation "F₀" => (ℂ × Z)

/-- Presentations are required only on the target and only at the
fiberwise smooth points. -/
def targetCharts (N : ComplexBase B) : Prop :=
  ∀ δ : Model.Index.{u,v,w} D hg,
    JointReal.QuotientCover F₀ (Y := fun _ => S)
      (V := fun _ => (Model.representative δ).Total)
      (fun _ => (Model.representative δ).A) c H e N

theorem base_change (M : ComplexBase U) (N : ComplexBase B)
    (h : targetCharts.{u,v,w} (D := D) hg c N) :
    productPlots.{u,v,w} (D := D) hg c φ M N = descendedPlots hg c φ M N := by
  funext T q
  apply propext
  refine ⟨?_,pullback_comparison hg c φ M N T q⟩
  intro hq x
  obtain ⟨W,hW,hx,δ,d,hd,he⟩ := hq x
  refine ⟨W,hW,hx,δ,d,?_,he⟩
  let P := paramPart T W hW
  let b : P.Pts → ambient hg c δ := fun z => forget hg c δ (d z).val.1
  have hr := families_stable F₀ (X := fun _ => S)
    (V := fun _ => (Model.representative δ).Total)
    (fun _ => (Model.representative δ).A) c H e N
  refine FinitePlot.saturated_transfer (s := pulledFamilies hg c φ M N δ) hr
    (q := b) hd.2 (fun z => (h δ (d z).val.1).1) (fun z => (h δ (d z).val.1).2)
    (fun z => includeProduct hg c φ δ (d z)) ?_
  intro R k hk hr'
  exact ⟨M.stable P R (fun z => (d z).val.2) k hd.1 hk,hr'⟩

theorem finite_chart_bihol (hφ : ComplexBase.Hol M N φ)
    (h : targetCharts.{u,v,w} (D := D) hg c N) :
    let e := allEquiv.{u,v,w} (D := D) hg c φ a
    (∀ T q, sourcePlots hg c φ a M T q →
      productPlots hg c φ M N T (fun z => e (q z))) ∧
    (∀ T q, productPlots hg c φ M N T q →
      sourcePlots hg c φ a M T (fun z => e.symm (q z))) :=
  ⟨product_forward hg c φ a hφ,
    (inverse_iff_descent hg c φ a hφ).mpr (base_change hg c φ M N h)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
