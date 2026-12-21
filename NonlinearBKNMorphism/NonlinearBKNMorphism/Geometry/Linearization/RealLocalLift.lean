import NonlinearBKNMorphism.Geometry.Linearization.RealVerticalFrame
import NonlinearBKNMorphism.Geometry.Correspondence.SmoothProjection

/-!
Smoothness and naturality of the local coefficient of a real connection.
The derivative of a lift in a fiber direction will use the transition
law at a fixed base point.
-/

noncomputable section
open Filter VectorField
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Graphs.Hamiltonian

namespace NonlinearBKNMorphism.Linearization.RealChart

set_option maxHeartbeats 900000

universe u v w
variable {B V : Type u} {X : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ, B) ∞ S]
    {f : X → S}

local notation "E" => B × V
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IV" => 𝓘(ℝ,V)
namespace Patch
variable (C C' : Patch B V f) (u : SmoothSection B V f) (H : RealConnection B V f)
    {x : X} {y : B × V} {s : S}

section
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ B] [IsManifold IX ∞ X]

omit [IsManifold IB ∞ S] in
theorem in_base (hs : u.map s ∈ C.c.source) : s ∈ C.d.source := by
  have e := C.maps _ hs
  rwa [u.right] at e

theorem chart (hs : u.map s ∈ C.c.source) : ChartAt u C.coords (C.d s) := by
  have hi := C.in_base u hs
  refine ⟨(C.base_inverse.contMDiffAt
    (C.d.open_target.mem_nhds (C.d.map_source hi))).of_le (by simp),?_,?_⟩
  · change ContMDiffAt IX IV 2 C.g (u.map (C.d.symm (C.d s)))
    rw [C.d.left_inv hi]
    exact (C.fiber_at hs).of_le (by simp)
  · change C.c.symm (C.d s,localSection u C.coords (C.d s)) = u.map (C.d.symm (C.d s))
    rw [C.point u hs,C.c.left_inv hs,C.d.left_inv hi]

omit [IsManifold IB ∞ S] in
theorem graph_near (hs : u.map s ∈ C.c.source) :
    ∀ᶠ t in 𝓝 (C.d s), u.map (C.d.symm t) ∈ C.c.source ∧ C.d (C.d.symm t) = t := by
  have hi := C.in_base u hs
  have he : u.map (C.d.symm (C.d s)) ∈ C.c.source := by rwa [C.d.left_inv hi]
  filter_upwards [(u.smooth.continuous.continuousAt.comp
    (C.d.symm.continuousAt (C.d.map_source hi))).eventually
      (C.c.open_source.eventually_mem he), C.d.open_target.eventually_mem (C.d.map_source hi)]
      with t ht ht'
  exact ⟨ht,C.d.right_inv ht'⟩

theorem chart_near (hs : u.map s ∈ C.c.source) :
    ∀ᶠ t in 𝓝 (C.d s), ChartAt u C.coords t := by
  filter_upwards [C.graph_near u hs] with t ht
  rw [← ht.2]
  exact C.chart u ht.1

end

omit [FiniteDimensional ℝ V] in
theorem axis (hx : x ∈ C.c.source) (v : B) :
    D E E C.c x (H.lift x v) =
      (D B B C.d (f x) v,localLift H C.coords (C.c x) (D B B C.d (f x) v)) := by
  apply Prod.ext
  · rw [C.base_deriv H hx (H.lift x v),show D E B f x (H.lift x v) = v from H.right x v]
  · change (D E E C.c x (H.lift x v)).2 = D E V C.g (C.c.symm (C.c x))
      (H.lift (C.c.symm (C.c x))
        (D B B C.d.symm (C.c x).1 (D B B C.d (f x) v)))
    rw [C.c.left_inv hx,C.projects _ hx,C.back_base (C.maps _ hx),C.fiber_deriv hx (H.lift x v)]

omit [FiniteDimensional ℝ V] in
theorem lifted_axis (hy : y ∈ C.c.target) (a : B) :
    (a,localLift H C.coords y a) =
      D E E C.c (C.c.symm y) (H.lift (C.c.symm y) (D B B C.d.symm y.1 a)) := by
  obtain ⟨x,hx,rfl⟩ := C.c.surjOn hy
  rw [C.c.left_inv hx,C.projects _ hx,C.axis H hx,
    chart_inverse C.d _ (C.maps _ hx) C.base_forward C.base_inverse a]

omit [FiniteDimensional ℝ V] in
theorem axis_smooth (hy : y ∈ C.c.target) (a : B) :
    ContDiffAt ℝ ∞ (fun z => (a,localLift H C.coords z a)) y := by
  apply (chart_horizontal H (C.inverse_at hy)
    (C.forward_at (C.c.map_target hy)) (a,0)).congr_of_eventuallyEq
  filter_upwards [C.c.open_target.eventually_mem hy] with z hz
  rw [C.lifted_axis H hz]
  have e : f ∘ C.c.symm =ᶠ[𝓝 z] C.d.symm ∘ Prod.fst :=
    (C.c.open_target.eventually_mem hz).mono fun _ h => C.projection h
  have hd : MDifferentiableAt IX IB Prod.fst z :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
  have hi := (C.base_inverse.contMDiffAt
    (C.d.open_target.mem_nhds (C.domain_base hz))).mdifferentiableAt (by simp)
  have de := e.mfderiv_eq (I := IX) (I' := IB)
  rw [mfderiv_comp z ((H.smoothProjection _).mdifferentiableAt (by simp))
    ((C.inverse_at hz).mdifferentiableAt (by simp)), mfderiv_comp z hi hd,
    mfderiv_eq_fderiv,hasFDerivAt_fst.fderiv] at de
  exact congrArg (fun v => D E E C.c (C.c.symm z) (H.lift (C.c.symm z) v))
    (DFunLike.congr_fun de.symm (a,0))

omit [FiniteDimensional ℝ V] in
theorem smooth_lift (hy : y ∈ C.c.target) : ContDiffAt ℝ ∞ (localLift H C.coords) y := by
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  intro a
  exact (C.axis_smooth H hy a).snd.contDiffWithinAt


end Patch
end NonlinearBKNMorphism.Linearization.RealChart
