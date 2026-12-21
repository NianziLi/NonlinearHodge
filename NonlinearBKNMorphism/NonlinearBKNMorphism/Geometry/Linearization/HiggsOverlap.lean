import NonlinearBKNMorphism.Geometry.Linearization.AtlasOfProducts
import NonlinearBKNMorphism.Geometry.Linearization.HiggsAtlas

/-!
# Fiber transitions of the linearized Higgs field

Two adapted product charts determine the overlap in `HiggsCharts` on
a neighborhood of each section value. The transition only uses the
underlying charts and is holomorphic on the fixed fiber.
-/

noncomputable section

open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Linearization.Curved.ProductChart

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

/-- The complete change of fiber coordinates along a smooth section,
including the vertical differential at every point of the overlap germ. -/
theorem higgs_overlap (C C' : ProductChart P W) (u : SmoothSection B V P.f) {s : S}
    (hs : s ∈ C.domain u) (hs' : s ∈ C'.domain u) :
    let zi := C.localGraph u (C.d s)
    let zj := C'.localGraph u (C'.d s)
    ∃ K : W → W, ContDiffAt ℂ 2 K zi ∧ K zi = zj ∧
      (∀ᶠ y in 𝓝 zi, C'.c.symm (C'.d s,K y) = C.c.symm (C.d s,y) ∧
        ∀ a : P.T10 (C.c.symm (C.d s,y)),
          fderiv ℂ K y (readCoord (fiberComponentD B V C.g (C.c.symm (C.d s,y))) a.val) =
            readCoord (fiberComponentD B V C'.g (C.c.symm (C.d s,y))) a.val) := by
  let z := C.localGraph u (C.d s)
  let K := fun a => C.transition C' (C.d s,a)
  have hi : ContinuousAt (fun y : W => (C.d s,y)) z :=
    continuousAt_const.prodMk_nhds continuousAt_id
  have ht := C.in_target hs
  have h₀ : C.c.symm (C.point u s) ∈ C'.c.source := by rwa [C.point_inv hs]
  have h : ∀ᶠ y in 𝓝 z, (C.d s,y) ∈ C.c.target ∧ C.c.symm (C.d s,y) ∈ C'.c.source :=
    hi.eventually ((C.c.open_target.eventually_mem ht).and
      ((C.c.symm.continuousAt ht).eventually (C'.c.open_source.eventually_mem h₀)))
  refine ⟨K,?_,?_,?_⟩
  · let _ := FiniteDimensional.completeSpace ℂ W
    obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp h
    have hd : DifferentiableOn ℂ K U := by
      intro y hy
      obtain ⟨ha,hb⟩ := hU hy
      exact (C.rel_transition C' ha hb).fiber.differentiableWithinAt
    have ha := NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_contDiffOn_complex
      ho hd
    exact (ha.contDiffAt (ho.mem_nhds hz)).of_le (by simp)
  · change C'.g (C.c.symm (C.point u s)) = C'.g (u.map (C'.d.symm (C'.d s)))
    rw [C.point_inv hs, C'.d.left_inv (C'.in_base hs')]
  · filter_upwards [h] with y hy
    obtain ⟨hv,he⟩ := C.fiber_change C' hy.1 hy.2
    have eb : C.baseTransition C' (C.d s) = C'.d s := by
      unfold baseTransition
      rw [C.d.left_inv (C.in_base hs)]
    exact ⟨(congrArg (fun t => C'.c.symm (t,K y)) eb.symm).trans he,
      fun a => (hv.vertical a).symm⟩

end NonlinearBKNMorphism.Linearization.Curved.ProductChart
