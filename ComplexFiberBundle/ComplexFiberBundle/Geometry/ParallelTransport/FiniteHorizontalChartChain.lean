import ComplexFiberBundle.Geometry.ParallelTransport.HorizontalChainAtlasCriterion
import ComplexFiberBundle.Geometry.ParallelTransport.VerticalComplexCoordinates

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace NzLean.HolomorphicConnections.RealBundleTransport
open Definition310 (timeInterval)
open HorizontalChain Beltrami

universe u

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ, TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ, Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ, Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f}

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

/-- Smoothness of a change between two product charts, computed in
the preferred manifold chart at the point of overlap. -/
private theorem productTransition_smooth (P : ComplexBundle n m Y f)
    (i j : S × Y) (y : X) (hi : y ∈ (P.chart i).source) (hj : y ∈ (P.chart j).source) :
    ContDiffAt ℝ ∞ (fun z => P.chart i ((P.chart j).symm z)) (P.chart j y) := by
  let c := chartAt (TotalModel n m) y
  let v := fun z => (P.chart j).symm z
  have h₁ := (P.smooth_coordinates j y hj).2
  have h₂ := (P.smooth_coordinates i y hi).1
  have hv : v (P.chart j y) = y := (P.chart j).left_inv hj
  have hd : ContDiffAt ℝ ∞ (fun z => P.chart i (c.symm z)) (c (v (P.chart j y))) := by
    rw [hv]
    exact h₂
  have hc : ContinuousAt v (P.chart j y) :=
    (P.chart j).continuousAt_symm ((P.chart j).map_source hj)
  apply (hd.comp (f := fun z => c (v z)) (P.chart j y) h₁).congr_of_eventuallyEq
  have hmem : v (P.chart j y) ∈ c.source := by
    rw [hv]
    exact mem_chart_source _ y
  filter_upwards [hc.eventually (c.open_source.eventually_mem hmem)] with z hz
  change P.chart i (v z) = P.chart i (c.symm (c (v z)))
  rw [c.left_inv hz]

/-- The vertical block of a real product-chart transition is preserved.
Apply the given tensor compatibility twice, using J² = -1. -/
private theorem transition_vertical (P : ComplexBundle n m Y f)
    (i j : S × Y) (y : X) (hi : y ∈ (P.chart i).source) (hj : y ∈ (P.chart j).source)
    (a : Coord m) :
    let T := transitionD (P.chart j) (P.chart i) y
    T (0,a) = (0,(T (0,a)).2) := by
  let T := transitionD (P.chart j) (P.chart i) y
  have h := P.change_J j i y hj hi (P.J j (P.chart j y) a)
  have hz : (T (0,P.J j (P.chart j y) (P.J j (P.chart j y) a))).1 = 0 :=
    congrArg Prod.fst h
  rw [P.square_J j _ ((P.chart j).map_source hj),show ((0,-a) : TotalModel n m) =
    -((0,a) : TotalModel n m) by simp,map_neg,Prod.fst_neg,neg_eq_zero] at hz
  exact Prod.ext hz rfl

/-- Take one real product chart and straighten its given vertical
complex structure. We check the differential condition in every
overlapping product chart. -/
theorem verticalComplexChart_exists (P : ComplexBundle n m Y f) (x : X) :
    ∃ c : VerticalComplexChart P, x ∈ c.total.source := by
  obtain ⟨i,hi⟩ := P.covers x
  obtain ⟨e,he,_,h⟩ := Beltrami.verticalComplexCoordinates (J := P.J i)
    (P.chart i).open_target ((P.chart i).map_source hi)
    (fun z hz => (P.smooth_J i z hz).contDiffWithinAt) (P.square_J i) (P.integrable i)
  refine ⟨{ base := chartAt (Coord n) i.1
            total := (P.chart i).trans e
            base_source := fun y hy => P.patch_in i.1 ((P.chart_source i y).mp hy.1).1
            projection := ?_
            base_changes := ?_
            smooth_coordinates := ?_
            vertical_complex := ?_ },⟨hi,he⟩⟩
  · intro y hy
    exact (h _ hy.2).1.trans (congrArg Prod.fst (P.chart_eq i y hy.1))
  · intro s y hy hs
    have hi' := mdifferentiable_chart (I := 𝓘(ℂ,Coord n)) i.1
    have hs' := mdifferentiable_chart (I := 𝓘(ℂ,Coord n)) s
    constructor
    · apply mdifferentiableAt_iff_differentiableAt.mp
      exact ((hs'.mdifferentiableAt hs).comp_of_eq _
        (hi'.mdifferentiableAt_symm ((chartAt (Coord n) i.1).map_source hy))
        ((chartAt (Coord n) i.1).left_inv hy))
    · apply mdifferentiableAt_iff_differentiableAt.mp
      exact ((hi'.mdifferentiableAt hy).comp_of_eq _
        (hs'.mdifferentiableAt_symm ((chartAt (Coord n) s).map_source hs))
        ((chartAt (Coord n) s).left_inv hs))
  · intro y hy
    obtain ⟨h₁,h₂⟩ := P.smooth_coordinates i y hy.1
    obtain ⟨_,hd,hd',_⟩ := h (P.chart i y) hy.2
    have eq := (chartAt (TotalModel n m) y).left_inv (mem_chart_source _ y)
    constructor
    · apply ContDiffAt.comp (g := e) (f := fun z =>
        P.chart i ((chartAt (TotalModel n m) y).symm z)) _ _ h₁
      rw [eq]
      exact hd
    · have ht : ContDiffAt ℝ ∞ (fun z => chartAt (TotalModel n m) y ((P.chart i).symm z))
          (e.symm (e (P.chart i y))) := by
        rw [e.left_inv (show P.chart i y ∈ e.source from hy.2)]
        exact h₂
      exact ht.comp _ hd'
  · intro j y hj hy a
    let v := fun z => P.chart i ((P.chart j).symm z)
    let T := transitionD (P.chart j) (P.chart i) y
    have hv : DifferentiableAt ℝ v (P.chart j y) :=
      (productTransition_smooth P i j y hy.1 hj).differentiableAt (by simp)
    have hvy : v (P.chart j y) = P.chart i y := congrArg (P.chart i) ((P.chart j).left_inv hj)
    obtain ⟨_,hd,_,hc⟩ := h (P.chart i y) hy.2
    have hd' : DifferentiableAt ℝ e (v (P.chart j y)) := by
      rw [hvy]
      exact hd.differentiableAt (by simp)
    have heq : transitionD (P.chart j) ((P.chart i).trans e) y =
        (fderiv ℝ e (P.chart i y)).comp T := by
      change fderiv ℝ (e ∘ v) (P.chart j y) = _
      rw [fderiv_comp _ hd' hv,hvy]
      rfl
    dsimp only
    rw [heq,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
    have ht : T (0,P.J j (P.chart j y) a) =
        (0,P.J i (P.chart i y) (T (0,a)).2) := P.change_J j i y hj hy.1 a
    rw [ht]
    exact (hc (T (0,a)).2).trans (congrArg (fun z : TotalModel n m =>
      (0,Complex.I • (fderiv ℝ e (P.chart i y) z).2)) (transition_vertical P i j y hy.1 hj a).symm)

theorem universalAdaptedChains (A : OneZeroConnection P) (hc : CompleteConnection A) :
    UniversalAdaptedChains A :=
  (universalAdaptedChains_iff A hc).mpr (verticalComplexChart_exists P)

/-- Finite compatible steps for arbitrary prescribed endpoints, including
reverse time and the single-step chain over a degenerate segment. -/
theorem finiteHorizontalChartChain (A : OneZeroConnection P) (hc : CompleteConnection A)
    (γ : ℝ → S) (hg : SmoothBase n γ) (a b : ℝ) (ha : a ∈ timeInterval)
    (hb : b ∈ timeInterval) (x : X) (hx : f x = γ a) :
    ∃ h : ℝ → X, h a = x ∧ SmoothTotal P h ∧ IsHorizontalOn A γ timeInterval h ∧
      (∀ c, c a = x → IsHorizontalOn A γ timeInterval c → Set.EqOn c h timeInterval) ∧
      AdaptedChain A γ h a b :=
  universalAdaptedChains A hc γ hg a b ha hb x hx

end NzLean.HolomorphicConnections.RealBundleTransport
