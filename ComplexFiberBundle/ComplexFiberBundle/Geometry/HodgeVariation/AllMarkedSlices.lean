import ComplexFiberBundle.Geometry.HodgeVariation.ActualModelPullback
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedSmoothComparison
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalModelRegularity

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

open JointReal ProductChart
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable [Nonempty S] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
  [T2Space G] [SecondCountableTopology G]

/-- The geometric smooth-quotient and slice chart conditions can
be checked on each isomorphism type independently. -/
theorem slices_by_type (surface : Oriented D)
    (hc : MarkedCoordinates N D c) (hφ : ComplexBase.Hol M N φ)
    (slices : ∀ δ : Model.Index.{u,v,w} D hg, SliceAtlas (c := c) (F := F₀) (Model.representative δ).pr hg)
    (r : ∀ δ : Model.Index.{u,v,w} D hg, Plots (ambient hg c δ))
    (hsource : ∀ δ : Model.Index.{u,v,w} D hg, QuotientCover (Y := Y)
      (V := fun _ => (Model.representative δ).Total) F₀
      (fun t => (moved hg a δ t).A) (fun t => markedCurveCharts (a t) (c (φ t))) H e M)
    (htarget : ∀ δ, (slices δ).Presented (r δ)) :
    ∀ T q, sourcePlots hg c φ a M T q →
      jointPlots hg c r T (fun z => compare hg c φ a (q z)) := by
  apply combine hg c φ a r
  intro δ
  obtain ⟨hT,hC,hE⟩ := (Model.representative δ).pr.regularity
  exact presented_comparison_hol hg surface (Model.representative δ).pr hc hφ a
    (slices δ) (r δ) (hsource δ) (htarget δ)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
