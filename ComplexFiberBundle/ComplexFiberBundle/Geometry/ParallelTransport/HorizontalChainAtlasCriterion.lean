import ComplexFiberBundle.Geometry.ParallelTransport.AdaptedLiftWindows
import ComplexFiberBundle.Geometry.ParallelTransport.TensorLiftWindows

/-! # The atlas criterion for finite horizontal evolutions

For integrability expressed by adapted charts there is a finite chain
in such charts. For a vertical tensor with vanishing Nijenhuis tensor
we obtain the real chain and reduce its adaptation exactly to the
existence of vertical holomorphic coordinates along the lifted arc.
The degenerate segment of the constant path detects the necessity
of that coordinate condition at any prescribed point.
-/

noncomputable section
open Set
open scoped Manifold ContDiff
open NzLean.HolomorphicConnections.Definition310 (timeInterval)
open NzLean.HolomorphicConnections.HorizontalChain

universe u

namespace NzLean.DifferentialGeometry.Bundle214

/-- The coordinate presentation of integrability in Lemma 2.14. -/
def AtlasTransport : Prop :=
  ∀ {B V : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {X S Y : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace Y] [ChartedSpace V Y]
    {f : X → S} (G : ComplexFiberBundle (B := B) (V := V) (Y := Y) f)
    (p : Lift10 G)
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    (hp : IsLift10 G p)
    (_ : Complete (horizontalSystem G p hp)) (γ : ℝ → S)
    (_ : SmoothPath (horizontalSystem G p hp) γ)
    (a b : ℝ) (_ : a ∈ timeInterval) (_ : b ∈ timeInterval)
    (x : X) (_ : f x = γ a),
    ∃ h : ℝ → X, h a = x ∧ SmoothLift (horizontalSystem G p hp) h ∧
      Horizontal (horizontalSystem G p hp) γ timeInterval h ∧
      (∀ c, c a = x → Horizontal (horizontalSystem G p hp) γ timeInterval c →
        Set.EqOn c h timeInterval) ∧
      Chain (fun O => ∃ c : Coord G, c.total.source = O) (horizontalSystem G p hp) γ h a b

theorem atlasTransport : AtlasTransport.{u} := by
  intro B V _ _ _ _ X S Y _ _ _ _ _ _ _ f G p _ _ hp hc γ hg a b ha hb x hx
  exact adaptedLiftWindows G p hp hc γ hg a b ha hb x hx

end NzLean.DifferentialGeometry.Bundle214

namespace NzLean.HolomorphicConnections.RealBundleTransport

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ, TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ, Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ, Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f}

/-- Universal chain property for the fixed connection on the tensor
bundle. The chart condition refers to its actual vertical tensor. -/
def UniversalAdaptedChains (A : OneZeroConnection P) : Prop :=
  ∀ γ, SmoothBase n γ → ∀ a b, a ∈ timeInterval → b ∈ timeInterval →
    ∀ x, f x = γ a → ∃ h, h a = x ∧ SmoothTotal P h ∧
      IsHorizontalOn A γ timeInterval h ∧
      (∀ c, c a = x → IsHorizontalOn A γ timeInterval c → Set.EqOn c h timeInterval) ∧
      AdaptedChain A γ h a b

/-- Even a single-point chain on each constant path forces coverage by
actual fiber-holomorphic charts on the original tensor bundle. -/
theorem universalAdaptedChains_iff (A : OneZeroConnection P) (hc : CompleteConnection A) :
    UniversalAdaptedChains A ↔ ∀ x, ∃ c : VerticalComplexChart P, x ∈ c.total.source := by
  constructor
  · intro all x
    let γ : ℝ → S := fun _ => f x
    have hg : SmoothBase n γ := by
      refine ⟨continuousOn_const,?_⟩
      intro s t ht hs j
      let v := Definition310.velocity (F := Coord n)
      let p := fun _ : ℝ => chartAt (Coord n) s (f x)
      have fixed (k : ℕ) : ∃ w : Coord n, v^[k] p = fun _ => w := by
        induction k with
        | zero => exact ⟨chartAt (Coord n) s (f x),rfl⟩
        | succ k ih =>
          obtain ⟨w,hw⟩ := ih
          refine ⟨0, ?_⟩
          rw [Function.iterate_succ_apply',hw]
          funext r
          change derivWithin (Function.const ℝ w) timeInterval r = 0
          rw [derivWithin_const]
          rfl
      obtain ⟨w,hw⟩ := fixed j
      change DifferentiableWithinAt ℝ (v^[j] p) timeInterval t
      rw [hw]
      exact differentiableWithinAt_const _
    have ht : (0 : ℝ) ∈ timeInterval := left_mem_Icc.mpr zero_le_one
    obtain ⟨h,hx,_,_,_,N,s,V,hn,_,hs,_,_,_,legs⟩ :=
      all γ hg 0 0 ht ht x rfl
    have leg := legs 0 hn
    rw [hs] at leg
    obtain ⟨_,init,l,r,i,O,Z,Q,h0,_,_,⟨c,rfl⟩,_,_,maps,_,_⟩ := leg
    obtain ⟨_,_,hq,_,_,_,im⟩ := maps _ init
    have src := (im 0 h0).2
    rw [hq,hx] at src
    exact ⟨c,src⟩
  · intro cover γ hg a b ha hb x hx
    obtain ⟨h, h0, hs, hh, hu, _, test⟩ := tensorLiftWindows A hc γ hg a b ha hb x hx
    exact ⟨h, h0, hs, hh, hu, test.mpr (fun t _ => cover (h t))⟩

/-- Full assertion in the real product and tensor presentation. -/
def TensorTransport : Prop :=
  ∀ {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ, TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ, Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ, Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f}
    (A : OneZeroConnection P) (_ : CompleteConnection A),
    (UniversalAdaptedChains A ↔ ∀ x, ∃ c : VerticalComplexChart P, x ∈ c.total.source) ∧
    ∀ (γ : ℝ → S) (_ : SmoothBase n γ) (a b : ℝ) (_ : a ∈ timeInterval)
    (_ : b ∈ timeInterval) (x : X) (_ : f x = γ a),
    ∃ h : ℝ → X, h a = x ∧ SmoothTotal P h ∧ IsHorizontalOn A γ timeInterval h ∧
      (∀ c, c a = x → IsHorizontalOn A γ timeInterval c → Set.EqOn c h timeInterval) ∧
      Chain (fun O => ∃ i, (P.chart i).source = O) (productSystem A) γ h a b ∧
      (AdaptedChain A γ h a b ↔
        ∀ t ∈ uIcc a b, ∃ c : VerticalComplexChart P, h t ∈ c.total.source)

theorem tensorTransport : TensorTransport.{u} := by
  intro n m X S Y _ _ _ _ _ _ _ _ _ _ _ _ f P A hc
  exact ⟨universalAdaptedChains_iff A hc,tensorLiftWindows A hc⟩

end NzLean.HolomorphicConnections.RealBundleTransport

namespace NzLean.HolomorphicConnections

/-- Finite transport on an adapted atlas, and the real transport and
precise criterion for a fiber-holomorphic refinement on a tensor bundle. -/
theorem horizontalChainAtlasCriterion :
    NzLean.DifferentialGeometry.Bundle214.AtlasTransport.{u} ∧
    RealBundleTransport.TensorTransport.{u} :=
  ⟨NzLean.DifferentialGeometry.Bundle214.atlasTransport, RealBundleTransport.tensorTransport⟩

end NzLean.HolomorphicConnections
end
