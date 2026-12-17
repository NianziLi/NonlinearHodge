import ComplexFiberBundle.Geometry.ParallelTransport.RadialEndpoint
import ComplexFiberBundle.Geometry.ComplexBundles.FiberTangentGeometry
import ComplexFiberBundle.Geometry.ComplexBundles.FiberHolomorphicAtlas

/-! Holomorphic maps on the actual fiber with its sliced atlas. -/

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

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] in
/-- A map into the actual level set is holomorphic as soon as its
inclusion is. In an adapted chart the fiber chart is projection to the
second coordinate. This supplies the converse to the existing inclusion
theorem, without assuming a chart on a separate typical fiber. -/
theorem corestrictD (P : AdaptedFibration E B V f U) (hi : P.atlas.InverseHolomorphic)
    {G : Type u} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {Y : Type v} [TopologicalSpace Y] [ChartedSpace G Y]
    {a : Y} {z : Y → Fiber f o}
    (d : MDifferentiableAt 𝓘(ℂ,G) 𝓘(ℂ,E) (fun y => (z y).val) a) :
    letI := P.atlas.fiberChartedSpace o
    MDifferentiableAt 𝓘(ℂ,G) 𝓘(ℂ,V) z a := by
  let := P.atlas.fiberChartedSpace o
  let : IsManifold 𝓘(ℂ,V) ∞ (Fiber f o) := P.atlas.fiber_isManifold_of_inverseHolomorphic o hi
  let : IsManifold 𝓘(ℂ,V) 1 (Fiber f o) := IsManifold.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  let e := chartAt V (z a)
  let i := P.atlas.fiberIndex o (z a)
  have hy : (z a).val ∈ (P.atlas.chart i).source := by
    rw [P.atlas.source]
    exact (P.atlas.fiberPoint o (z a)).property
  have dt := (chartD P i hy).comp a d
  have de : MDifferentiableAt 𝓘(ℂ,G) 𝓘(ℂ,V) (fun y => e (z y)) a :=
    (mdifferentiableAt_prod_module_iff _).mp dt |>.2
  have he : z a ∈ e.source := mem_chart_source _ _
  have di := (mdifferentiable_chart (I := 𝓘(ℂ,V)) (z a)).mdifferentiableAt_symm
    (e.map_source he)
  apply (di.comp a de).congr_of_eventuallyEq
  filter_upwards [d.continuousAt.eventually
    ((P.atlas.chart i).open_source.eventually_mem hy)] with y hy'
  exact (e.left_inv (show z y ∈ e.source from chartMem P i hy')).symm

namespace Travel

variable (T : Travel P A C)

def forward (z : S × Fiber f o) := T.endAt z.1 z.2.val

/-- The inverse is transport back along the same segment. The arbitrary
anchor is used only outside the inverse image of the ball. -/
def backward (a : Fiber f o) (x : X) : S × Fiber f o := by
  classical
  exact (f x,if h : f x ∈ C.domain then ⟨T.endAt o x,T.projects h C.center⟩ else a)

theorem backVal (a : Fiber f o) {x : X} (hx : f x ∈ C.domain) :
    (T.backward a x).2.val = T.endAt o x := by
  simp [backward,hx]

theorem forwardD (H : Holomorphic P A) (z : S × Fiber f o) (hz : z.1 ∈ C.domain) :
    letI := P.atlas.fiberChartedSpace o
    MDifferentiableAt (𝓘(ℂ,B).prod 𝓘(ℂ,V)) 𝓘(ℂ,E) T.forward z := by
  let := P.atlas.fiberChartedSpace o
  have db : MDifferentiableAt (𝓘(ℂ,B).prod 𝓘(ℂ,V)) 𝓘(ℂ,B) Prod.fst z :=
    mdifferentiableAt_fst
  have dy : MDifferentiableAt (𝓘(ℂ,B).prod 𝓘(ℂ,V)) 𝓘(ℂ,V) Prod.snd z :=
    mdifferentiableAt_snd
  have dz : MDifferentiableAt (𝓘(ℂ,B).prod 𝓘(ℂ,V)) 𝓘(ℂ,E)
      (fun q : S × Fiber f o => q.2.val) z :=
    (P.atlas.fiberInclusion_mdifferentiableAt o H.inv z.2).comp z dy
  have hm : f z.2.val ∈ C.domain := z.2.property.symm ▸ C.center
  rw [← modelWithCornersSelf_prod] at db dz ⊢
  let : ChartedSpace (B × V) (S × Fiber f o) := prodChartedSpace B S V (Fiber f o)
  exact T.endpointHolomorphic H hz hm db dz

theorem backwardD (H : Holomorphic P A) (a : Fiber f o) {x : X} (hx : f x ∈ C.domain) :
    letI := P.atlas.fiberChartedSpace o
    MDifferentiableAt 𝓘(ℂ,E) (𝓘(ℂ,B).prod 𝓘(ℂ,V)) (T.backward a) x := by
  let := P.atlas.fiberChartedSpace o
  have d : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E)
      (fun y => (T.backward a y).2.val) x := by
    have dm := T.endpointHolomorphic (G := E) (Y := X) H (b := fun _ => o) (z := id)
      (a := x) C.center hx mdifferentiableAt_const mdifferentiableAt_id
    apply dm.congr_of_eventuallyEq
    filter_upwards [(P.atlas.holomorphic x).continuousAt.eventually
      (C.isOpen.eventually_mem hx)] with y hy
    exact T.backVal a hy
  have dv := corestrictD P H.inv (z := fun y => (T.backward a y).2) d
  exact (P.atlas.holomorphic x).prodMk dv

end Travel

end ComplexFiberBundle.Geometry.ParallelTransport.Radial
end
