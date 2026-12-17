import ComplexFiberBundle.Geometry.HodgeVariation.AutomorphicPeriod
import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicPeriodPotentials

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ComplexConjugate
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

/-- The same lifts record the Čech jumps on the curve and the periods
of both classes on the chosen deck group. -/
theorem lifted_holomorphic_potentials [ChartedSpace (Coord 1) Y]
    [IsManifold IY ∞ Y] [CompactSpace Y] [T2Space Y] (z w : TopOne Y)
    (hz : projection 1 Y z = 0) (hw : projection 1 Y w = 0) :
    ∃ _ : ChartedSpace ℂ Y, ∃ (ι : Type) (O : ι → Opens Y)
      (J : ι → ι → Y → ℂ →L[ℂ] ℂ) (_ : GoodDiscs O J),
    ∃ (f g : ι → Y → ℂ) (x y : ι → ι → ℂ) (F G : C → ℂ),
      (∀ i, MDifferentiableOn IC IC (f i) (O i)) ∧
      (∀ i, MDifferentiableOn IC IC (g i) (O i)) ∧
      HasJumps O f x ∧ HasJumps O g y ∧
      (∀ (a : Γ) t, F (a • t) = F t + P.period z a) ∧
      (∀ (a : Γ) t, G (a • t) = G t + P.period w a) ∧
      (∀ i t, P.p t ∈ O i → ∀ᶠ u in 𝓝 t, F u - F t = f i (P.p u) - f i (P.p t)) ∧
      (∀ i t, P.p t ∈ O i → ∀ᶠ u in 𝓝 t, G u - G t = g i (P.p u) - g i (P.p t)) := by
  obtain ⟨A,ι,_,O,J,D,f,g,x,y,a,b,hf,hg,hx,hy,ha,hb,hfa,hgb⟩ :=
    holomorphic_potentials z w hz hw
  obtain ⟨F,hF,hf'⟩ := P.potential_on a O f hfa
  obtain ⟨G,hG,hg'⟩ := P.potential_on b O g hgb
  rw [ha] at hF
  rw [hb] at hG
  exact ⟨A,ι,O,J,D,f,g,x,y,F,G,hf,hg,hx,hy,hF,hG,hf',hg'⟩

omit [LocallyPathConnectedSpace Y] in
theorem single_disc [ChartedSpace ℂ Y] {ι : Type} {O : ι → Opens Y}
    {J : ι → ι → Y → ℂ →L[ℂ] ℂ} (D : GoodDiscs O J) (i : ι)
    (hi : (O i : Set Y).Nonempty) : SimplyConnectedSpace (O i) := by
  have h := D.doubles i i
  rw [Set.inter_self] at h
  exact h hi

theorem zero_of_constant_potentials [ConnectedSpace Y]
    {ι : Type} {O : ι → Opens Y} (cov : ∀ s, ∃ i, s ∈ O i)
    {z : TopOne Y} {g : ι → Y → ℂ} {G : C → ℂ}
    (hG : ∀ (a : Γ) t, G (a • t) = G t + P.period z a)
    (hg : ∀ i t, P.p t ∈ O i → ∀ᶠ u in 𝓝 t, G u - G t = g i (P.p u) - g i (P.p t))
    (c : ∀ i, ∃ v, ∀ t ∈ O i, g i t = v) : z = 0 := by
  let : PathConnectedSpace Y := pathConnectedSpace_iff_univ.mpr
    (isOpen_univ.isConnected_iff_isPathConnected.mp isConnected_univ)
  have hc : IsLocallyConstant G := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    obtain ⟨i,hi⟩ := cov (P.p t)
    obtain ⟨v,hv⟩ := c i
    filter_upwards [hg i t hi,P.cover.continuous.continuousAt
      ((O i).isOpen.mem_nhds hi)] with u hu h
    exact sub_eq_zero.mp (hu.trans (sub_eq_zero.mpr ((hv _ h).trans (hv _ hi).symm)))
  apply P.period_injective
  rw [map_zero]
  funext a
  obtain ⟨t⟩ := (inferInstance : Nonempty C)
  have h := hc.apply_eq_of_preconnectedSpace (a • t) t
  rw [hG] at h
  exact add_left_cancel (h.trans (add_zero (G t)).symm)

end ComplexFiberBundle.Geometry.PeriodMaps.CupPairing
end
