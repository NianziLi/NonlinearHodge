import NonlinearBKNMorphism.Geometry.Products.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-! # Smoothness and the differential of the projection in adapted charts -/

noncomputable section
namespace NonlinearBKNMorphism.Products
open scoped Manifold ContDiff
open Set

variable {X Y S B V W : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
  {p : X → S} {q : Y → S}

section Transitions

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

section Projection

open Filter
open scoped Topology

variable [ChartedSpace B S]
  (C : ∀ t : Pairs p q, Adapted B V W t)

def baseMap (t : Pairs p q) := p t.val.1

theorem base_coordinate (hc : ∀ t, (C t).base = chartAt B (baseMap t))
    (t : Pairs p q) :
    letI := fiberAtlas C
    writtenInExtChartAt 𝓘(𝕜, B × V × W) 𝓘(𝕜, B) t baseMap =ᶠ[𝓝 ((C t).chart t)]
      (Prod.fst : B × V × W → B) := by
  let _ := fiberAtlas C
  have hm : t ∈ (C t).chart.source := ⟨(C t).ha, (C t).hb⟩
  filter_upwards [(C t).chart.open_target.mem_nhds ((C t).chart.map_source hm)] with r hr
  let y := (C t).chart.symm r
  have hy : y ∈ (C t).source := (C t).chart.map_target hr
  change chartAt B (baseMap t) (p y.val.1) = r.1
  rw [← hc t, ← ((C t).left y.val.1 hy.1).2]
  exact congrArg Prod.fst ((C t).chart.right_inv hr)

theorem smooth_projection (hp : Continuous p)
    (hc : ∀ t, (C t).base = chartAt B (baseMap t)) :
    letI := fiberAtlas C
    ContMDiff 𝓘(𝕜, B × V × W) 𝓘(𝕜, B) ∞ (baseMap : Pairs p q → S) := by
  let _ := fiberAtlas C
  intro t
  rw [contMDiffAt_iff]
  refine ⟨(hp.comp continuous_subtype_val.fst).continuousAt, ?_⟩
  exact (contDiff_fst.contDiffAt.congr_of_eventuallyEq
    (base_coordinate (𝕜 := 𝕜) C hc t)).contDiffWithinAt

theorem projection_derivative (hp : Continuous p)
    (hc : ∀ t, (C t).base = chartAt B (baseMap t)) (t : Pairs p q)
    (a : B × V × W) :
    letI := fiberAtlas C
    (mfderiv 𝓘(𝕜, B × V × W) 𝓘(𝕜, B) baseMap t a : B) = a.1 := by
  let _ := fiberAtlas C
  have hd := (smooth_projection (𝕜 := 𝕜) C hp hc).mdifferentiable (by decide) t
  rw [mfderiv, ite_eq_left hd]
  have h : range 𝓘(𝕜, B × V × W) = univ := Set.range_id
  rw [h, fderivWithin_univ]
  have hf := (base_coordinate (𝕜 := 𝕜) C hc t).fderiv_eq (𝕜 := 𝕜)
  change (fderiv 𝕜 (writtenInExtChartAt 𝓘(𝕜, B × V × W) 𝓘(𝕜, B) t baseMap)
    ((C t).chart t)) a = _
  rw [hf, hasFDerivAt_fst.fderiv]
  rfl

end Projection
end Transitions
end NonlinearBKNMorphism.Products
