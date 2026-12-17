import ComplexFiberBundle.Geometry.HodgeVariation.ChartSheetLaw

noncomputable section
open Filter Topology NonlinearHodge.PaperGeometry
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.ComplexGeometry.AssociatedBundle
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal
open scoped Manifold ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X G : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [Group G] [TopologicalSpace G]
    {L : LieCharts G} {D : Type} [TopologicalSpace D] {Δ : Type*} [Group Δ] [MulAction Δ D]
    {π : D → X} {M N : Δ →* G} {τ : X → ℂ → D} {g : X → ℂ → G}
    {P : HolomorphicHiggsAtlas (chartAt ℂ : X → _) L}



/-- Descent to the quotient, with the same answer for every choice of
local lift and solution of the frame equation. -/
theorem descend_higgs_atlas [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    (ss : SemisimpleGroup G)
    (hfree : ∀ a b : D, π b = π a → ∃! γ : Δ, γ • a = b)
    {I : Type*} (R : I → I → Prop) (M : I → Δ →* G) (u : I → SheetForm L X D)
    (law : ∀ i, SheetLaw π (M i) (u i))
    (hM : ∀ i j, R i j → ∃ a : G, ∀ γ, M j γ * a = a * M i γ)
    (hv : ∀ i j, ∀ a : G, (∀ γ, M j γ * a = a * M i γ) →
      ∀ p : X, ∀ z ∈ (chartAt ℂ p).target, ∀ t, Siu.LiftGerm π p z t →
        ∀ w, u j p t z w = L.frameAd a (u i p t z w))
    (hp : ∀ i, ∃ P τ g, Presents P π (M i) (u i) τ g) :
    ∃ F : Quot R → HolomorphicHiggsAtlas.Classes (chartAt ℂ : X → _) L,
      ∀ i P τ g, Presents P π (M i) (u i) τ g → F (Quot.mk R i) = Quot.mk _ P := by
  classical
  choose P τ g h using hp
  have compatible (i j : I) (e : R i j) : HolomorphicHiggsAtlas.Iso (P i) (P j) := by
    obtain ⟨a,ha⟩ := hM i j e
    exact (h i).iso_of_intertwiner ss hfree (law j) (h j) a ha (hv i j a ha)
  refine ⟨Quot.lift (fun i => Quot.mk _ (P i))
    (fun i j e => Quot.sound (compatible i j e)),?_⟩
  intro i Q σ k hQ
  exact Quot.sound ((h i).iso ss hfree (law i) hQ)

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
