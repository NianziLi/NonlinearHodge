import ComplexFiberBundle.Geometry.HodgeVariation.PositivePeriods
import ComplexFiberBundle.Geometry.HodgeVariation.LiftedPeriods
import ComplexFiberBundle.Geometry.HodgeVariation.PeriodExtension
import ComplexFiberBundle.Geometry.HodgeVariation.HeisenbergComparison

/-!
# The period pairing on the kernel of the holomorphic coefficient map

The polygon generators are fixed in the deck group. Hence the same
alternating form works in all fibers admitting that marking. Vanishing
of a period pairing amounts to a central lifting equation, equivalently
the coboundary equation on a common system of coordinate discs.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ComplexConjugate
open NzLean.HolomorphicConnections.PolygonEdgePresentation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.WeilCriterion
open ComplexFiberBundle.Geometry.PeriodMaps.Automorphic
namespace ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
open DirectImage RealPeriod Cohomology
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
local notation "IC" => 𝓘(ℂ,ℂ)
local notation "IY" => 𝓘(ℂ,Coord 1)

variable {Y C Γ : Type} [TopologicalSpace Y] [TopologicalSpace C]
    [Group Γ] [MulAction Γ C] [SimplyConnectedSpace C] [LocallyPathConnectedSpace Y]
    (P : DeckCover Y C Γ)

variable {n : ℕ} (M : (FreeGroup (Letter n) ⧸ normalRelator n) ≃* Γ)
    (onto : Surjective P.p)
    [ChartedSpace (Coord 1) Y] [IsManifold IY ∞ Y] [CompactSpace Y] [T2Space Y]

include onto in
/-- The period pairing vanishes on two holomorphic differential classes. -/
theorem isotropic_kernel (z w : TopOne Y)
    (hz : projection 1 Y z = 0) (hw : projection 1 Y w = 0) :
    S M (P.period z) (P.period w) = 0 := by
  obtain ⟨_,_,O,J,D,f,g,x,y,F,G,hf,hg,hx,hy,hF,hG,hf',hg'⟩ :=
    lifted_holomorphic_potentials P z w hz hw
  have c := cupExact_hol D.frames D.discs D.pair hf hg hx hy
  exact (central_iff M _ _ (P.period_mul z) (P.period_mul w)).mp
    ((cupExact_iff_heisenberg P onto D.covers (single_disc D) D.pair hx hy hF hG hf' hg').mp c)

include onto in
/-- A holomorphic differential class whose mixed period pairing
vanishes must itself vanish. -/
theorem mixed_kernel [ConnectedSpace Y] (z : TopOne Y)
    (hz : projection 1 Y z = 0) :
    S M (fun a => conj (P.period z a)) (P.period z) = 0 → z = 0 := by
  intro h
  obtain ⟨_,_,O,J,D,_,g,_,y,_,G,_,hg,_,hy,_,hG,_,hg'⟩ :=
    lifted_holomorphic_potentials P z z hz hz
  let p := fun a => conj (P.period z a)
  have hp (a b : Γ) : p (a * b) = p a + p b := by
    unfold p
    rw [P.period_mul, map_add]
  have hx : HasJumps O (fun i t => conj (g i t)) (fun i j => conj (y i j)) := by
    intro i j s hi hj
    dsimp only
    rw [← hy i j s hi hj,map_sub]
  have hF (a : Γ) (t : C) : conj (G (a • t)) = conj (G t) + p a := by
    rw [hG,map_add]
  have hf' (i) (t : C) (ht : P.p t ∈ O i) :
      ∀ᶠ u in 𝓝 t, conj (G u) - conj (G t) = conj (g i (P.p u)) - conj (g i (P.p t)) := by
    filter_upwards [hg' i t ht] with u hu
    rw [← map_sub,hu,map_sub]
  have c := (cupExact_iff_heisenberg P (F := fun t => conj (G t))
    onto D.covers (single_disc D) D.pair hx hy hF hG hf' hg').mpr
    ((central_iff M p _ hp (P.period_mul z)).mpr h)
  exact zero_of_constant_potentials P D.covers hG hg'
    (constant_of_cupExact_conj D.frames D.discs D.pair D.covers hg hy c)

end ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
end
