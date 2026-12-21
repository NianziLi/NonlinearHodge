import NonlinearBKNMorphism.Geometry.Correspondence.RelativeHiggsField

/-!
# Detecting holomorphicity along the fibers via two maps

Neither projection need be immersive. It suffices that the two
vertical differentials have zero common kernel.
-/

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs
open ComplexCoordinates

set_option maxHeartbeats 800000

universe u v v' w z z' a c
variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}
  {I : TotalJ P} {K : TotalJ Q}
  {D : Type u} {M : Type a} {N : Type c}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (B × D) M] [IsManifold 𝓘(ℝ, B × D) ∞ M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace D N] [IsManifold 𝓘(ℝ, D) ∞ N]
  {R : ComplexFiberBundleOver B D M S N} {J : TotalJ R}

open ComplexFiberBundle.Geometry.DolbeaultOperators
open Linearization Linearization.Curved Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates


namespace SmoothMorphism

variable (F : SmoothMorphism R P) (G : SmoothMorphism R Q)
  {θ : HiggsTensor P} {η : HiggsTensor Q} {φ : HiggsTensor R}

theorem joint_relative
    (hi : ∀ x, Function.Injective (fun v => (F.dv x v,G.dv x v)))
    (hf : F.FiberwiseHolomorphic) (hg : G.FiberwiseHolomorphic)
    (hF : F.IsHiggs J I φ θ) (hG : G.IsHiggs J K φ η)
    (hθ : θ.Relative) (hη : η.Relative) : φ.Relative := by
  let _ : FiniteDimensional ℂ D := Module.Finite.of_restrictScalars_finite ℝ ℂ D
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  let _ : FiniteDimensional ℂ W := Module.Finite.of_restrictScalars_finite ℝ ℂ W
  intro C y hy b
  obtain ⟨A,ha⟩ := product_at P (F.map (C.c.symm y))
  obtain ⟨T,ht⟩ := product_at Q (G.map (C.c.symm y))
  have hn : Tendsto (fun z => (y.1,z)) (𝓝 y.2) (𝓝 y) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  have hm := (F.smooth (C.c.symm y)).continuousAt.tendsto.comp
    (C.invAt hy).continuousAt.tendsto
  have hk := (G.smooth (C.c.symm y)).continuousAt.tendsto.comp
    (C.invAt hy).continuousAt.tendsto
  have he := hn.eventually ((C.c.open_target.eventually_mem hy).and
    ((hm.eventually (A.c.open_source.eventually_mem ha)).and
      (hk.eventually (T.c.open_source.eventually_mem ht))))
  let f := F.fiberMap C A y.1
  let g := G.fiberMap C T y.1
  let r := θ.onFiber A b (A.d (C.d.symm y.1))
  let s := η.onFiber T b (T.d (C.d.symm y.1))
  refine Immersed.holomorphic_along (f := fun z => (f z,g z))
    (b := fun w => (r w.1,s w.2)) ?_ ?_ ?_ ?_
  · exact he.mono fun z hz =>
      (F.fiberMap_complex C A hf (y := (y.1,z)) hz.1 hz.2.1).prodMk
        (G.fiberMap_complex C T hg (y := (y.1,z)) hz.1 hz.2.2)
  · have ha' : DifferentiableAt ℂ f y.2 := F.fiberMap_complex C A hf hy ha
    have ht' : DifferentiableAt ℂ g y.2 := G.fiberMap_complex C T hg hy ht
    rw [ha'.fderiv_prodMk ht']
    intro u v e
    have el : fderiv ℂ f y.2 u = fderiv ℂ f y.2 v := congrArg Prod.fst e
    have er : fderiv ℂ g y.2 u = fderiv ℂ g y.2 v := congrArg Prod.snd e
    unfold f at el
    unfold g at er
    rw [F.fiberMap_deriv C A hf hy ha,F.fiberMap_deriv C A hf hy ha] at el
    rw [G.fiberMap_deriv C T hg hy ht,G.fiberMap_deriv C T hg hy ht] at er
    let L := fun w => (⟨C.back y w,C.back_vertical hy w⟩ : verticalSpace B D R.f (C.c.symm y))
    have hl : F.dv _ (L u) = F.dv _ (L v) := A.fiber_injective ha el
    have hr : G.dv _ (L u) = G.dv _ (L v) := T.fiber_injective ht er
    have e' : L u = L v := hi _ (Prod.ext hl hr)
    exact (C.back_fiber hy u).symm.trans
      ((congrArg (fun a : verticalSpace B D R.f (C.c.symm y) =>
        fiberComponentD B D C.g (C.c.symm y) a.val) e').trans (C.back_fiber hy v))
  · filter_upwards [he] with z hz
    have ha' : DifferentiableAt ℂ f z := F.fiberMap_complex C A hf (y := (y.1,z)) hz.1 hz.2.1
    have ht' : DifferentiableAt ℂ g z := G.fiberMap_complex C T hg (y := (y.1,z)) hz.1 hz.2.2
    rw [ha'.fderiv_prodMk ht']
    exact Prod.ext (F.fiberMap_related C A hf hF (y := (y.1,z)) hz.1 hz.2.1 b)
      (G.fiberMap_related C T hg hG (y := (y.1,z)) hz.1 hz.2.2 b)
  · have hr : DifferentiableAt ℂ r (f y.2) := by
      have e := hθ A _ (A.c.map_source ha) b
      rw [(A.over _ ha).2,F.over_apply,C.projection hy] at e
      exact e
    have hs : DifferentiableAt ℂ s (g y.2) := by
      have e := hη T _ (T.c.map_source ht) b
      rw [(T.over _ ht).2,G.over_apply,C.projection hy] at e
      exact e
    have h₁ : DifferentiableAt ℂ (Prod.fst : V × W → V) (f y.2,g y.2) :=
      differentiableAt_fst
    have h₂ : DifferentiableAt ℂ (Prod.snd : V × W → W) (f y.2,g y.2) :=
      differentiableAt_snd
    have l : DifferentiableAt ℂ (r ∘ Prod.fst : V × W → V) (f y.2,g y.2) :=
      hr.comp (f := Prod.fst) (f y.2,g y.2) h₁
    have k : DifferentiableAt ℂ (s ∘ Prod.snd : V × W → W) (f y.2,g y.2) :=
      hs.comp (f := Prod.snd) (f y.2,g y.2) h₂
    exact l.prodMk k

end SmoothMorphism
end NonlinearBKNMorphism.Graphs
