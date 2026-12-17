import ComplexFiberBundle.Geometry.HodgeVariation.SimplyConnectedPotential
import ComplexFiberBundle.Geometry.PeriodMaps.CoefficientSpaces

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ComplexConjugate
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.Suspension
namespace ComplexFiberBundle.Geometry.PeriodMaps.Automorphic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- A covering with its simply transitive deck action on each fiber. -/
structure DeckCover (Y C Γ : Type) [TopologicalSpace Y] [TopologicalSpace C]
    [Group Γ] [MulAction Γ C] where
  p : C → Y
  cover : IsCoveringMap p
  over_base : ∀ (g : Γ) x, p (g • x) = p x
  cont : ∀ g : Γ, Continuous (fun x : C => g • x)
  fiber : ∀ x y, p x = p y → ∃! g : Γ, g • x = y

namespace DeckCover

variable {Y C Γ : Type} [TopologicalSpace Y] [TopologicalSpace C]
  [Group Γ] [MulAction Γ C] (P : DeckCover Y C Γ)

/-- On the cover the primitive reproduces each prescribed local increment. -/
def Primitive (a : Code (complexCoeff Y) ⊤) (F : C → ℂ) : Prop :=
  ∀ x, ∀ᶠ y in 𝓝 x,
    F y - F x = a.rep (P.p x) (P.p y) - a.rep (P.p x) (P.p x)

private theorem code_patch (a : Code (complexCoeff Y) ⊤) (x : Y) :
    ∀ᶠ y in 𝓝 x, a.rep y - a.rep x ∈ complexCoeff Y y := by
  obtain ⟨b,hb⟩ := a.lift x trivial
  obtain ⟨c,hc⟩ := hb.self_of_nhds
  filter_upwards [hb,hc.eventually_nhds] with y hy hy'
  rw [show a.rep y - a.rep x = (a.rep y - b) - (a.rep x - b) by abel]
  exact (complexCoeff Y y).sub_mem hy ⟨c,hy'⟩

theorem primitive_exists [LocallyPathConnectedSpace Y] [SimplyConnectedSpace C]
    (a : Code (complexCoeff Y) ⊤) : ∃ F, P.Primitive a F := by
  have : LocallyPathConnectedSpace C := locPathConnected_of_covering P.cover
  choose U hu ho hi using fun x => mem_nhds_iff.mp (code_patch a x)
  let V := fun i => P.p ⁻¹' U i
  let w := fun i x => a.rep i (P.p x)
  have hc : CompatiblePotentials V w := by
    intro i j x hx hy
    obtain ⟨r,hr⟩ := hu i hx
    obtain ⟨s,hs⟩ := hu j hy
    filter_upwards [P.cover.continuous.continuousAt.eventually hr,
      P.cover.continuous.continuousAt.eventually hs] with y h₁ h₂
    have e := congrArg₂ (· - ·) (h₁.trans hr.self_of_nhds.symm) (h₂.trans hs.self_of_nhds.symm)
    simp only [Pi.sub_apply] at e
    change a.rep i (P.p y) - a.rep i (P.p x) = a.rep j (P.p y) - a.rep j (P.p x)
    linear_combination -e
  obtain ⟨F,hF⟩ := globalPotential V (fun i => (ho i).preimage P.cover.continuous)
    (fun x => ⟨P.p x,hi _⟩) w hc
  exact ⟨F,fun x => hF (P.p x) x (hi _)⟩

variable {P} {a b : Code (complexCoeff Y) ⊤} {F G : C → ℂ}

/-- The deck increment is independent of the chosen point of the cover. -/
theorem Primitive.deck_eq [PreconnectedSpace C] (hF : P.Primitive a F)
    (g : Γ) (x y : C) : F (g • x) - F x = F (g • y) - F y := by
  have h : IsLocallyConstant (fun z : C => F (g • z) - F z) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    filter_upwards [hF z,(P.cont g).continuousAt.eventually (hF (g • z))] with w hw hw'
    simp only [P.over_base] at hw'
    linear_combination hw' - hw
  exact h.apply_eq_of_preconnectedSpace x y

/-- A change of representative contributes only a pullback from downstairs
and an additive constant, hence does not alter the deck increment. -/
theorem Primitive.compare [PreconnectedSpace C] (hF : P.Primitive a F)
    (hG : P.Primitive b G) (e : cls _ a = cls _ b) (g : Γ) (x : C) :
    F (g • x) - F x = G (g • x) - G x := by
  obtain ⟨d,hd⟩ := (eq_classes a b).mp e
  have h : IsLocallyConstant (fun z => G z - F z - d (P.p z)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    obtain ⟨r,hr⟩ := hd (P.p z) trivial
    filter_upwards [hF z,hG z,P.cover.continuous.continuousAt.eventually hr]
      with w hw hw' hh
    have e' := hh.trans hr.self_of_nhds.symm
    simp only [Pi.sub_apply] at e'
    linear_combination hw' - hw + e'
  have eq := h.apply_eq_of_preconnectedSpace (g • x) x
  simp only [P.over_base] at eq
  linear_combination -eq

end DeckCover

end ComplexFiberBundle.Geometry.PeriodMaps.Automorphic
