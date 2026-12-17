import ComplexFiberBundle.Geometry.HodgeVariation.PeriodGenusRank
import ComplexFiberBundle.Geometry.HodgeVariation.AutomorphicCover

noncomputable section
open scoped Manifold ContDiff
open NzLean.HolomorphicConnections.PolygonEdgePresentation
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry.Suspension
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan

namespace ComplexFiberBundle.Geometry.PeriodMaps.Automorphic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ,ℂ) ⊤ Y] {g : ℕ}

/-- At a chosen vertex the surface generators act on the universal cover by the
endpoints of the lifts of the actual positively oriented polygon edges. -/
theorem surfaceDeckAt (hg : HasGenus Y g) (y : Y) :
    ∃ (C Γ : Type) (_ : TopologicalSpace C) (_ : Group Γ) (_ : MulAction Γ C)
      (_ : SimplyConnectedSpace C) (P : DeckCover Y C Γ) (_ : Function.Surjective P.p)
      (M : (FreeGroup (Letter g) ⧸ normalRelator g) ≃* Γ) (x : C) (_ : P.p x = y)
      (A : Presentation y g), ∀ i, ∃ β : Path x
        (M (QuotientGroup.mk' (normalRelator g) (FreeGroup.of i)) • x),
        ∀ t, P.p (β t) = A.α i t := by
  let _ : ConnectedSpace Y := hg.1
  let _ : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace ℂ Y
  obtain ⟨A⟩ := basedPresentation y (periodRankOfGenus hg y)
  obtain ⟨C,tc,sc,p,cp,onto,x,hx,D,hD⟩ := pointedUniversalDeck Y y
  let P : DeckCover Y C (deckGroup p) :=
    { p := p
      cover := cp
      over_base := deckGroup_preserves p
      cont := fun a => a.property.1
      fiber := fun a b hab => by
        obtain ⟨γ,hγ⟩ := deckGroup_transitive cp a b hab
        exact ⟨γ,hγ,fun δ hδ => deckGroup_free cp a δ γ (hδ.trans hγ.symm)⟩ }
  let J := (orderCorrection y).symm.trans (D.trans (deckHomeomorphismEquiv p).symm)
  refine ⟨C,deckGroup p,tc,inferInstance,inferInstance,sc,P,onto,A.iso.trans J,x,hx,A,?_⟩
  intro i
  rw [MulEquiv.trans_apply, A.iso_edge]
  exact hD (A.α i)

/-- Every compact Riemann surface of the given real period genus has an actual
simply connected cover with the marked surface group as its group of deck transformations. -/
theorem surfaceDeck (hg : HasGenus Y g) :
    ∃ (C Γ : Type) (_ : TopologicalSpace C) (_ : Group Γ) (_ : MulAction Γ C)
      (_ : SimplyConnectedSpace C) (P : DeckCover Y C Γ) (_ : Function.Surjective P.p),
      Nonempty ((FreeGroup (Letter g) ⧸ normalRelator g) ≃* Γ) := by
  let _ : ConnectedSpace Y := hg.1
  obtain ⟨C,Γ,t,h,a,d,P,e,M,_⟩ := surfaceDeckAt hg (Classical.arbitrary Y)
  exact ⟨C,Γ,t,h,a,d,P,e,⟨M⟩⟩

end ComplexFiberBundle.Geometry.PeriodMaps.Automorphic
