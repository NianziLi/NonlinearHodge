import ComplexFiberBundle.Geometry.Mabuchi.WeakReductionOfSections
import ComplexFiberBundle.Geometry.Mabuchi.SmoothReductionSections
import ComplexFiberBundle.Geometry.Mabuchi.FlatAssociatedQuotient
import ComplexFiberBundle.Geometry.Mabuchi.RelativePolarizedHarmonicForm

noncomputable section
open ComplexFiberBundle.Algebra.LieGroups
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.Lemma511 (PrincipalTotal pRep moveP)
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion (Sheet)
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable (S H : ComplexManifold.{0}) [Group H.carrier]
    [IsTopologicalGroup H.carrier] [LieGroup 𝓘(ℂ,H.model) ⊤ H.carrier] [ConnectedSpace H.carrier]
    {Γ D : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [TopologicalSpace D] [MulAction Γ D]
    (ρ : Γ →* H.carrier) (π : D → S.carrier) (inv : ∀ γ : Γ, ∀ d, π (γ • d) = π d)
    (cover : IsCoveringMap π ∧ Function.Surjective π)
    (A : DeckAtlas π inv)

local notation "P₀" => flatPrincipal S H ρ π inv (IsCoveringMap.continuous (And.left cover)) A
local notation "Pφ" => flatPrincipalAtlas S H ρ π inv (IsCoveringMap.continuous (And.left cover)) A

/-- The stabilizer reduction selected by an equivariant harmonic map is a
smooth subbundle, with differential splitting for the actual inclusion. -/
theorem harmonicFlatReduction
    (K : Subgroup H.carrier) (hH : IsComplexReductive H.model H.carrier)
    (hK : CompactRealFormVelocity H K)
    (w : S.carrier → S.model →L[ℝ] S.model →L[ℝ] ℝ)
    (h : D → H.carrier ⧸ K) (hh : harmonicOnQuotient S H π w K h)
    (R : Set (P₀).carrier) (hR : ∀ d g, pRep ρ d g ∈ R ↔ h d = QuotientGroup.mk g) :
    ∃ (E : Submodule ℝ H.model) (_a : ChartedSpace E K) (_b : LieGroup 𝓘(ℝ,E) ∞ K)
      (_c : ChartedSpace (S.model × E) R) (_m : IsManifold 𝓘(ℝ,S.model × E) ∞ R)
      (i : WeakReduction (S := S) (H := H) (P := P₀) Pφ K E (S.model × E) R),
      i.inc = Subtype.val ∧ i.hom = K.subtype ∧ i.split := by
  have : LieGroup 𝓘(ℝ,H.model) ∞ H.carrier := cartanRealLieGroup hH
  obtain ⟨E,a,b,hi,hs,hr⟩ := compactFormSlice H K hH hK
  let _ : TopologicalSpace (PrincipalTotal D ρ) := inferInstanceAs (TopologicalSpace (P₀).carrier)
  let _ : ChartedSpace (P₀).model (PrincipalTotal D ρ) := (P₀).charted
  have flat := flatSheetsOfHolomorphic S H (T := (P₀).model) ρ π cover
    (fun U τ ht => flatPrincipal_section S H ρ π inv (IsCoveringMap.continuous (And.left cover)) A U τ ht.1
      (fun z hz => (ht.2 z hz).1.continuousWithinAt) (fun z hz => (ht.2 z hz).2))
  have hsec := @smoothReductionSections S H _ _ _ D _ Γ _ _ (P₀).model _ _ _ _ _ ρ π inv cover.1 K w h hh
    _ (P₀).charted Pφ rfl (fun _ _ => rfl) flat R hR
  obtain ⟨c,m,i,h₁,h₂⟩ := weakReductionOfSections (S := S) (H := H) (P := P₀)
    (R := R) (D := E) Pφ hi hr hsec
  refine ⟨E,a,b,c,m,i,h₁,h₂,?_⟩
  unfold WeakReduction.split WeakReduction.dhom
  rw [h₂]
  exact hs

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
