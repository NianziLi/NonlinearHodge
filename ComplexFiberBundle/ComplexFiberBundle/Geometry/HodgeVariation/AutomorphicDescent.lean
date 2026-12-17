import ComplexFiberBundle.Geometry.HodgeVariation.AutomorphicPeriod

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

namespace DeckCover

variable {Y C Γ : Type} [TopologicalSpace Y] [TopologicalSpace C]
  [Group Γ] [MulAction Γ C] (P : DeckCover Y C Γ)

/-- A local sheet of a covering through each point of the base. -/
private theorem local_sheets [PathConnectedSpace Y] [Nonempty C] :
    ∃ s : Y → Y → C, ∀ y, ∀ᶠ z in 𝓝 y, ContinuousAt (s y) z ∧ P.p (s y z) = z := by
  have h (y : Y) : ∃ t : Y → C, ∀ᶠ z in 𝓝 y, ContinuousAt t z ∧ P.p (t z) = z := by
    obtain ⟨x,rfl⟩ := surjective_of_pointedCover P.cover y
    obtain ⟨e,hx,he⟩ := P.cover.isLocalHomeomorph x
    refine ⟨e.symm,?_⟩
    rw [he]
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz
    exact ⟨e.symm.continuousAt hz,e.right_inv hz⟩
  exact Classical.axiomOfChoice h

private theorem sheet_increment (F : C → ℂ) (u : Γ → ℂ)
    (hu : ∀ (g : Γ) x, F (g • x) = F x + u g)
    (s : Y → C) (x : C) (hc : ContinuousAt s (P.p x))
    (hp : ∀ᶠ z in 𝓝 (P.p x), P.p (s z) = z) :
    ∀ᶠ z in 𝓝 x, F z - F x = F (s (P.p z)) - F (s (P.p x)) := by
  obtain ⟨g,hg,_⟩ := P.fiber x (s (P.p x)) hp.self_of_nhds.symm
  obtain ⟨e,hx,he⟩ := P.cover.isLocalHomeomorph (g • x)
  have hs : s (P.p x) ∈ e.source := hg ▸ hx
  filter_upwards [(P.cont g).continuousAt.eventually (e.open_source.eventually_mem hx),
    (hc.comp P.cover.continuous.continuousAt).eventually (e.open_source.eventually_mem hs),
    P.cover.continuous.continuousAt.eventually hp] with z hz hz' hp'
  have eq : g • z = s (P.p z) := e.injOn hz hz' (by rw [← he,hp',P.over_base])
  rw [← eq,← hg,hu,hu,add_sub_add_right_eq_sub]

/-- Any function with constant additive deck increments descends to a
class of locally constant Čech cocycles. No regularity of F is required. -/
theorem primitive_descend [PathConnectedSpace Y] [Nonempty C]
    (F : C → ℂ) (u : Γ → ℂ) (hu : ∀ (g : Γ) x, F (g • x) = F x + u g) :
    ∃ a, P.Primitive a F := by
  obtain ⟨s,hs⟩ := P.local_sheets
  let r := fun y z => F (s y z)
  have inc (y : Y) (x : C)
      (h : ∀ᶠ z in 𝓝 (P.p x), ContinuousAt (s y) z ∧ P.p (s y z) = z) :
      ∀ᶠ z in 𝓝 x, F z - F x = r y (P.p z) - r y (P.p x) :=
    P.sheet_increment F u hu (s y) x h.self_of_nhds.1 (h.mono fun _ h' => h'.2)
  refine ⟨⟨r,?_⟩,fun x => inc _ x (hs _)⟩
  intro y _
  refine ⟨r y,?_⟩
  filter_upwards [(hs y).eventually_nhds] with z hz
  obtain ⟨x,rfl⟩ := surjective_of_pointedCover P.cover z
  refine ⟨r (P.p x) (P.p x) - r y (P.p x),?_⟩
  filter_upwards [P.cover.isOpenMap.image_mem_nhds
    ((inc y x hz).and (inc (P.p x) x (hs _)))] with w hw
  obtain ⟨v,hv,rfl⟩ := hw
  simp only [Pi.sub_apply]
  have eq := hv.2.symm.trans hv.1
  linear_combination eq

/-- Every additive character occurs as a period. First choose values on
one point of each fiber, then use the free action to extend equivariantly. -/
theorem period_surjective [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    [SimplyConnectedSpace C] (u : Γ → ℂ) (hu : ∀ g h, u (g * h) = u g + u h) :
    ∃ z, P.period z = u := by
  choose s hs using surjective_of_pointedCover P.cover
  have unique (x : C) := P.fiber (s (P.p x)) x (hs _)
  choose m hm using fun x => (unique x).exists
  let F := fun x => u (m x)
  have hF (g : Γ) (x : C) : F (g • x) = F x + u g := by
    have e : m (g • x) = g * m x :=
      (unique (g • x)).unique (hm _) (by rw [P.over_base,mul_smul,hm])
    unfold F
    rw [e,hu,add_comm]
  obtain ⟨a,ha⟩ := P.primitive_descend F u hF
  refine ⟨cls _ a,?_⟩
  funext g
  rw [P.period_eq ha g (Classical.arbitrary C),hF,add_sub_cancel_left]

end DeckCover

end ComplexFiberBundle.Geometry.PeriodMaps.Automorphic
