import NonlinearBKNMorphism.Geometry.Graphs.InducedAtlas
import NonlinearBKNMorphism.Geometry.Subfibrations.AdaptedMatrix

/-!
# Smoothness detected by an immersion

An injective coordinate differential has a smoothly varying left inverse
near the center. This lets one recover a smooth field from its image in
the ambient tangent bundle, even for a nonembedded immersion.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Immersed

open Filter ComplexCoordinates
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 850000

variable {D E X Z : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℝ,D) ∞ X]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z]

local notation "IX" => 𝓘(ℝ,D)
local notation "IZ" => 𝓘(ℝ,E)

omit [IsManifold 𝓘(ℝ,D) ∞ X] in
theorem smooth_of_injection {A : X → D →L[ℝ] E} {V : X → D} {x : X}
    (hA : ContMDiffAt IX 𝓘(ℝ,D →L[ℝ] E) ∞ A x)
    (hi : Function.Injective (A x))
    (hV : ContMDiffAt IX IZ ∞ (fun y => A y (V y)) x) :
    ContMDiffAt IX IX ∞ V x := by
  let _ := FiniteDimensional.completeSpace ℝ D
  obtain ⟨l,hl⟩ := Subfibrations.Adapted.choose_split _ hi
  let M (y : X) := l.comp (A y)
  have hM : ContMDiffAt IX 𝓘(ℝ,D →L[ℝ] D) ∞ M x :=
    (contMDiffAt_const (c := l)).clm_comp hA
  have inv : (M x).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ D,by ext a; exact (hl a).symm⟩
  apply ((inv.contDiffAt_map_inverse.comp_contMDiffAt hM).clm_apply
    (l.contDiff.contDiffAt.comp_contMDiffAt hV)).congr_of_eventuallyEq
  filter_upwards [hM.continuousAt.eventually inv.eventually_nhds] with y hy
  exact (hy.inverse_apply_eq.mpr rfl).symm

variable {f : X → Z} {p : X}

def matrix (D E : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {X Z : Type*}
    [TopologicalSpace X] [ChartedSpace D X] [TopologicalSpace Z] [ChartedSpace E Z]
    (f : X → Z) (p x : X) : D →L[ℝ] E :=
  fderiv ℝ ((chartAt E (f p) ∘ f) ∘ (chartAt D p).symm) (chartAt D p x)

section
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]

theorem matrix_apply (hf : ContMDiff IX IZ ∞ f) {x : X} (hx : x ∈ (chartAt D p).source)
    (hz : f x ∈ (chartAt E (f p)).source) (v : D) :
    matrix D E f p x (realD D D (chartAt D p) x v) =
      realD E E (chartAt E (f p)) (f x) (realD D E f x v) := by
  let c := chartAt D p
  let d := chartAt E (f p)
  have dc := (mdifferentiable_chart (I := IX) p).mdifferentiableAt hx
  have di := (mdifferentiable_chart (I := IX) p).symm.mdifferentiableAt (c.map_source hx)
  have dd := (mdifferentiable_chart (I := IZ) (f p)).mdifferentiableAt hz
  have df := (hf x).mdifferentiableAt (by simp)
  have dg : MDifferentiableAt IX IZ (d ∘ f) (c.symm (c x)) := by
    rw [c.left_inv hx]
    exact dd.comp x df
  have h := realD_comp (f := c.symm) (g := d ∘ f) (c x) dg di
  rw [realD_model,c.left_inv hx,realD_comp x dd df] at h
  change fderiv ℝ ((d ∘ f) ∘ c.symm) (c x) (realD D D c x v) = _
  rw [h,ContinuousLinearMap.comp_apply,realD_left_inv c hx dc di v]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
theorem matrix_smooth (hf : ContMDiff IX IZ ∞ f) (p : X) :
    ContMDiffAt IX 𝓘(ℝ,D →L[ℝ] E) ∞ (matrix D E f p) p := by
  have h : ContDiffWithinAt ℝ ∞ ((chartAt E (f p) ∘ f) ∘ (chartAt D p).symm)
      (Set.range (id : D → D)) (chartAt D p p) := (contMDiffAt_iff.mp (hf p)).2
  rw [Set.range_id,contDiffWithinAt_univ] at h
  have hc : ContMDiffAt IX IX ∞ (chartAt D p) p :=
    contMDiffOn_chart.contMDiffAt ((chartAt D p).open_source.mem_nhds (mem_chart_source _ _))
  exact (h.fderiv_right (m := ∞) (by simp)).comp_contMDiffAt hc

omit [IsManifold 𝓘(ℝ,D) ∞ X] [IsManifold 𝓘(ℝ,E) ∞ Z] in
theorem matrix_center (hf : ContMDiff IX IZ ∞ f) (p : X) :
    matrix D E f p p = realD D E f p := by
  unfold realD mfderiv
  rw [ite_eq_left ((hf p).mdifferentiableAt (by simp))]
  change _ = fderivWithin ℝ ((chartAt E (f p) ∘ f) ∘ (chartAt D p).symm)
    (Set.range (id : D → D)) (chartAt D p p)
  rw [Set.range_id,fderivWithin_univ]
  rfl

end

theorem smooth_along_iff (hf : ContMDiff IX IZ ∞ f)
    (hi : Function.Injective (realD D E f p)) (V : X → D) :
    ContMDiffAt IX IX ∞ (fun y => realD D D (chartAt D p) y (V y)) p ↔
    ContMDiffAt IX IZ ∞ (fun y =>
      realD E E (chartAt E (f p)) (f y) (realD D E f y (V y))) p := by
  have eq : (fun y => matrix D E f p y (realD D D (chartAt D p) y (V y))) =ᶠ[𝓝 p]
      fun y => realD E E (chartAt E (f p)) (f y) (realD D E f y (V y)) := by
    filter_upwards [(chartAt D p).open_source.mem_nhds (mem_chart_source _ _),
      (hf p).continuousAt.preimage_mem_nhds ((chartAt E (f p)).open_source.mem_nhds
        (mem_chart_source _ _))] with y hy hz
    exact matrix_apply hf hy hz _
  constructor
  · intro h
    exact ((matrix_smooth hf p).clm_apply h).congr_of_eventuallyEq eq.symm
  · intro h
    exact smooth_of_injection (matrix_smooth hf p) (by rwa [matrix_center hf])
      (h.congr_of_eventuallyEq eq)

end NonlinearBKNMorphism.Graphs.Immersed
