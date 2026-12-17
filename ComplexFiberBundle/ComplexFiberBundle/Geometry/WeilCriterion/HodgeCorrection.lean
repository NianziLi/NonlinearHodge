import ComplexFiberBundle.Geometry.PeriodMaps.CurveKahlerMetric
import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilDiscConnections

/-! # From degree-one Hodge comparison to local holomorphic functions

Represent a cocycle by unrestricted functions on the given patches. After
subtracting a representative of a locally constant class and a single
unrestricted function, the resulting germs are holomorphic. Changing the
center of the germ changes the function only by a local constant.
-/

noncomputable section
open Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry.Weil
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open ComplexFiberBundle.Geometry.PeriodMaps
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod

namespace ComplexFiberBundle.Geometry.WeilCriterion.HodgeCover

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

local notation "IC" => 𝓘(ℂ,ℂ)
local notation "IX" => 𝓘(ℂ,Coord 1)

variable {S ι : Type} [TopologicalSpace S] {O : ι → Opens S}

private theorem locallyConstantChange (p : Code (complexCoeff S) ⊤) (x : S) :
    ∀ᶠ y in 𝓝 x, ∃ c : ℂ, ∀ᶠ w in 𝓝 y, p.rep x w - p.rep y w = c := by
  obtain ⟨b,hb⟩ := p.lift x (by trivial)
  obtain ⟨a,ha⟩ := hb.self_of_nhds
  filter_upwards [hb,ha.eventually_nhds] with y hy hy'
  obtain ⟨d,hd⟩ := hy
  refine ⟨a-d,?_⟩
  filter_upwards [hy',hd] with w hw hw'
  rw [← hw,← hw']
  simp only [Pi.sub_apply]
  abel

variable [ChartedSpace ℂ S] [ChartedSpace (Coord 1) S] [IsManifold IX ∞ S]

private theorem ox_iff (h₁ : MDifferentiable IC IX (id : S → S))
    (h₂ : MDifferentiable IX IC (id : S → S)) (x : S) (f : S → ℂ) :
    f ∈ oxCoeff (Coord 1) S x ↔ ∀ᶠ y in 𝓝 x, MDifferentiableAt IC IC f y := by
  change (∀ᶠ y in 𝓝 x, ContMDiffAt IX IC ⊤ f y) ↔ _
  constructor
  · intro hf
    filter_upwards [hf] with y hy
    exact (hy.mdifferentiableAt (by simp)).comp y (h₁ y)
  · intro hf
    apply (analyticGerms_iff (Coord 1) x f).mp
    apply RelativeCurve.germ_of_mdiff
    filter_upwards [hf] with y hy
    exact hy.comp y (h₂ y)

variable [CompactSpace S] [T2Space S]

omit [ChartedSpace ℂ S] in
private theorem correction (p : OxCode 1 S) :
    ∃ (q : Code (complexCoeff S) ⊤) (b : S → ℂ),
      ∀ x : S, p.rep x - q.rep x - b ∈ oxCoeff (Coord 1) S x := by
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  obtain ⟨om,ho⟩ := Cohomology.curve_kahler S
  obtain ⟨u,hu⟩ := (degreeOneHodgeComparison ho).2.2.2.1 (clQ p)
  obtain ⟨q,rfl⟩ := Quot.exists_rep u
  rw [MapsCoeff.mapHOne_clQ,eq_classes] at hu
  obtain ⟨b,hb⟩ := hu
  exact ⟨q,b,fun x => hb x (by trivial)⟩

/-- The holomorphic representative and its locally constant ambiguity
on the original cover, without a dimension bound on Čech cohomology. -/
theorem germs (h₁ : MDifferentiable IC IX (id : S → S))
    (h₂ : MDifferentiable IX IC (id : S → S)) (cov : ∀ x, ∃ i, x ∈ O i)
    (z : ι → ι → S → ℂ) (hz : ∀ i j, MDifferentiableOn IC IC (z i j) (O i ∩ O j))
    (hc : ∀ i j k x, x ∈ O i → x ∈ O j → x ∈ O k → z i j x + z j k x = z i k x) :
    ∃ u : ι → S → S → ℂ,
      (∀ i x, x ∈ O i → ∀ᶠ y in 𝓝 x, MDifferentiableAt IC IC (u i x) y) ∧
      (∀ i x, ∀ᶠ y in 𝓝 x, ∃ c : ℂ, ∀ᶠ w in 𝓝 y, u i y w = u i x w + c) ∧
      ∀ i j x, x ∈ O i → x ∈ O j → ∀ᶠ w in 𝓝 x, z i j w = u j x w - u i x w := by
  choose k hk using cov
  let t : ι → S → ℂ := fun i y => z (k y) i y
  have ht (i j : ι) (y : S) (hi : y ∈ O i) (hj : y ∈ O j) :
      t j y - t i y = z i j y := by
    unfold t
    rw [← hc (k y) i j y (hk y) hi hj,add_sub_cancel_left]
  have ho (i j : ι) (x : S) (hi : x ∈ O i) (hj : x ∈ O j) :
      t j - t i ∈ oxCoeff (Coord 1) S x := by
    apply (ox_iff h₁ h₂ _ _).mpr
    have U := (O i).isOpen.inter (O j).isOpen
    filter_upwards [U.mem_nhds ⟨hi,hj⟩] with y hy
    apply ((hz i j).mdifferentiableAt (U.mem_nhds hy)).congr_of_eventuallyEq
    filter_upwards [U.mem_nhds hy] with w hw using ht i j w hw.1 hw.2
  let p : OxCode 1 S := {
    rep := fun x => t (k x)
    lift := by
      intro x _
      refine ⟨t (k x),?_⟩
      filter_upwards [(O (k x)).isOpen.mem_nhds (hk x)] with y hy
      exact ho (k x) (k y) y hy (hk y) }
  obtain ⟨q,b,hb⟩ := correction p
  let u : ι → S → S → ℂ := fun i x => t i - q.rep x - b
  refine ⟨u,?_,?_,?_⟩
  · intro i x hi
    apply (ox_iff h₁ h₂ _ _).mp
    have he : u i x = (t i - t (k x)) + (p.rep x - q.rep x - b) := by
      change t i - q.rep x - b = (t i - t (k x)) + (t (k x) - q.rep x - b)
      abel
    rw [he]
    exact (oxCoeff (Coord 1) S x).add_mem (ho (k x) i x (hk x) hi) (hb x)
  · intro i x
    filter_upwards [locallyConstantChange q x] with y hy
    obtain ⟨c,hc'⟩ := hy
    refine ⟨c,?_⟩
    filter_upwards [hc'] with w hw
    simp only [u,Pi.sub_apply,← hw]
    abel
  · intro i j x hi hj
    filter_upwards [(O i).isOpen.mem_nhds hi,(O j).isOpen.mem_nhds hj] with w hwi hwj
    rw [← ht i j w hwi hwj]
    simp only [u,Pi.sub_apply]
    abel

end ComplexFiberBundle.Geometry.WeilCriterion.HodgeCover
end
