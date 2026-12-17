import ComplexFiberBundle.Geometry.ParallelTransport.FiberSliceAtlas
import Mathlib.Topology.FiberBundle.Trivialization

/-! The radial holomorphic bundle trivialization and its endpoint property. -/

open TopologicalSpace Set Filter Metric
open NonlinearHodge NonlinearHodge.PaperGeometry
open NzLean.HolomorphicConnections.Definition310
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplexFiberBundle.Geometry.ParallelTransport.Radial

set_option maxHeartbeats 2400000

universe u v w

open NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas (Fiber)
open CoverDolbeault SplittingCochains
open NzLean.HolomorphicConnections.RealBundleTransport
variable {X S E B V ι : Type u}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [TopologicalSpace S] [T2Space S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
  {f : X → S} {U : OpenCover X ι}
  (P : AdaptedFibration E B V f U)
  (A : SmoothConnection (E := E) (B := B) (f := f) P.atlas.smoothHomForms)
variable {P A} {o : S} {C : Patch B o}

namespace Travel

variable (T : Travel P A C)

theorem forwardProjects (z : S × Fiber f o) (hz : z.1 ∈ C.domain) :
    f (T.forward z) = z.1 :=
  T.projects (z.2.property.symm ▸ C.center) hz

theorem forwardBackward (a : Fiber f o) {x : X} (hx : f x ∈ C.domain) :
    T.forward (T.backward a x) = x := by
  change T.endAt (f x) (T.backward a x).2.val = x
  rw [T.backVal a hx]
  exact T.roundTrip hx C.center

theorem backwardForward (a : Fiber f o) (z : S × Fiber f o) (hz : z.1 ∈ C.domain) :
    T.backward a (T.forward z) = z := by
  have h := T.forwardProjects z hz
  refine Prod.ext h (Subtype.ext ?_)
  rw [T.backVal a (h.symm ▸ hz)]
  have e := T.roundTrip (x := z.2.val) (z.2.property.symm ▸ C.center) hz
  rw [z.2.property] at e
  exact e

/-- The whole inverse image of the coordinate ball is trivialized,
using the actual central level set as fiber. -/
def productChart (H : Holomorphic P A) (a : Fiber f o) :
    Bundle.Trivialization (Fiber f o) f where
  toFun := T.backward a
  invFun := T.forward
  source := f ⁻¹' C.domain
  target := C.domain ×ˢ univ
  baseSet := C.domain
  open_baseSet := C.isOpen
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl
  map_source' _ hx := ⟨hx,mem_univ _⟩
  map_target' z hz := by
    change f (T.forward z) ∈ C.domain
    rw [T.forwardProjects z hz.1]
    exact hz.1
  left_inv' _ hx := T.forwardBackward a hx
  right_inv' z hz := T.backwardForward a z hz.1
  open_source := C.isOpen.preimage (continuous_iff_continuousAt.mpr
    fun x => (P.atlas.holomorphic x).continuousAt)
  open_target := C.isOpen.prod isOpen_univ
  continuousOn_toFun _ hx := by
    let := P.atlas.fiberChartedSpace o
    exact (T.backwardD H a hx).continuousAt.continuousWithinAt
  continuousOn_invFun z hz := by
    let := P.atlas.fiberChartedSpace o
    exact (T.forwardD H z hz.1).continuousAt.continuousWithinAt

theorem productHolomorphic (H : Holomorphic P A) (a : Fiber f o) :
    letI := P.atlas.fiberChartedSpace o
    (T.productChart H a).toOpenPartialHomeomorph.MDifferentiable
      𝓘(ℂ,E) (𝓘(ℂ,B).prod 𝓘(ℂ,V)) := by
  let := P.atlas.fiberChartedSpace o
  exact ⟨fun _ hx => (T.backwardD H a hx).mdifferentiableWithinAt,
    fun z hz => (T.forwardD H z hz.1).mdifferentiableWithinAt⟩

/-- Identify the inverse chart on each fiber with the endpoint of
the unique horizontal lift in Definition 3.10. -/
theorem productEndpoint (H : Holomorphic P A) (a : Fiber f o) (b : S)
    (hb : b ∈ C.domain) (z : Fiber f o)
    (sol : ∃ c : TotalPath P, LiftsFrom P A (C.path C.center hb)
      ⟨z.val,z.property.trans (C.arc_zero C.center b).symm⟩ c) :
    (T.productChart H a).toOpenPartialHomeomorph.symm (b,z) =
      (parallelTransportAt P A (C.path C.center hb)
        ⟨z.val,z.property.trans (C.arc_zero C.center b).symm⟩ sol).val := by
  obtain ⟨c,he,hs,h⟩ := T.solves b z.val (z.property.symm ▸ C.center) hb
  have hh : IsHorizontalLift P A (C.path C.center hb) c := by
    have aux {u v : S} (hu : u ∈ C.domain) (hv : v ∈ C.domain) (e : u = v) :
        C.path hu hb = C.path hv hb := by subst v; rfl
    rw [← aux (show f z.val ∈ C.domain from z.property.symm ▸ C.center)
      C.center z.property]
    exact h
  change T.curve b z.val 1 = _
  rw [he]
  exact (parallelTransportAt_eq P A _ _ sol c ⟨hs,hh⟩).symm

end Travel

end ComplexFiberBundle.Geometry.ParallelTransport.Radial
end
