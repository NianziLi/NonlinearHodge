import ComplexFiberBundle.Geometry.HodgeVariation.LocalPeriodFrame
import ComplexFiberBundle.Geometry.PeriodMaps.CurveTestFrames

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TensorProduct
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
open LocalSheaf Flat Picard
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000


section General
variable {S E : Type} [TopologicalSpace S] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E S] {k : ℕ} {W : Opens S}
  {M : S → Type} [∀ t, AddCommGroup (M t)] [∀ t, Module (AnalyticStalk E t) (M t)]
  {P : Reg M}

theorem frame_of_regular (h : Good P)
    (e : ∀ t, t ∈ W → M t ≃ₗ[AnalyticStalk E t] (Fin k → AnalyticStalk E t))
    (reg : ∀ s ∈ W, ∀ a : Fin k → ∀ t, AnalyticStalk E t,
      (∀ i, OReg E s (a i)) → ∃ u, P s u ∧
        ∀ᶠ t in 𝓝 s, ∀ ht : t ∈ W, e t ht (u t) = (fun i => a i t)) :
    IsFrame P W (fun t h => e t h) := by
  intro s hs x
  constructor
  · intro hx
    choose a ha he using fun i => (good_O E).full s (e s hs (x s) i)
    obtain ⟨u,hu,eu⟩ := reg s hs a ha
    have h₀ : u s = x s := (e s hs).injective ((eu.self_of_nhds hs).trans (funext he))
    refine ⟨a,ha,?_⟩
    filter_upwards [eu,h.separated hu hx h₀] with t ht e'
    intro ht' i
    rw [← e']
    exact congrFun (ht ht') i
  · rintro ⟨a,ha,e'⟩
    obtain ⟨u,hu,eu⟩ := reg s hs a ha
    apply h.congr _ hu
    filter_upwards [eu,e',W.isOpen.eventually_mem hs] with t ht he ht'
    exact (e t ht').injective ((ht ht').trans (funext (he ht')).symm)

theorem eval_O {s : S} (u : ∀ t, AnalyticStalk E t) (h : OReg E s u) :
    (u s).val = Germ.ofFun (l := 𝓝 s) (fun t => analyticValue E t (u t)) ∧
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ (fun t => analyticValue E t (u t)) s := by
  obtain ⟨v,hv⟩ := h
  have h' : (u s).val = Germ.ofFun v := hv.self_of_nhds
  have e : (fun t => analyticValue E t (u t)) =ᶠ[𝓝 s] v :=
    hv.mono fun t ht => analyticValue_rep (s := t) ht
  refine ⟨h'.trans (Germ.coe_eq.mpr e.symm),?_⟩
  obtain ⟨y,hy,hy'⟩ := (u s).property
  exact hy'.self_of_nhds.congr_of_eventuallyEq (e.trans (Germ.coe_eq.mp (hy.trans h')).symm)

theorem entries_of_frame
    {e : ∀ t, t ∈ W → M t ≃ₗ[AnalyticStalk E t] (Fin k → AnalyticStalk E t)}
    (h : IsFrame P W (fun t h => e t h))
    {s : S} (hs : s ∈ W) (x : ∀ t, M t) (hx : P s x) :
    ∀ᶠ y in 𝓝 s, ∀ hy : y ∈ W, entries (e s hs (x s)) y =
      fun j => analyticValue E y (e y hy (x y) j) := by
  obtain ⟨u,hu,he⟩ := (h s hs x).mp hx
  have a (j : Fin k) : ∀ᶠ y in 𝓝 s,
      entries (e s hs (x s)) y j = analyticValue E y (u j y) := by
    apply Germ.coe_eq.mp
    rw [entries_eq,he.self_of_nhds hs j]
    exact (eval_O (u j) (hu j)).1
  filter_upwards [he,Filter.eventually_all.mpr a] with y ey ay
  intro hy
  funext j
  rw [ey hy j]
  exact ay j

end General

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
