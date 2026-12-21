import NonlinearBKNMorphism.Geometry.Linearization.RealFlatAxes
import NonlinearBKNMorphism.Geometry.Linearization.RealSectionChange

/-!
The curvature of the induced real connection is the negative of the
vertical linearization of ambient curvature. Vanishing on the preferred
base axes suffices for all vector fields.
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

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] in
theorem curvature_tensor {Γ : B × V → B →L[ℝ] V} {v w : B → B} {p : B × V}
    (hΓ : DifferentiableAt ℝ Γ p)
    (hv : DifferentiableAt ℝ v p.1) (hw : DifferentiableAt ℝ w p.1) :
    curvature Γ v w p = curvature Γ (fun _ => v p.1) (fun _ => w p.1) p := by
  have d (a : B → B) (ha : DifferentiableAt ℝ a p.1) (b : B) (z : V) :
      fderiv ℝ (lift Γ a) p (b,z) =
        Γ p (fderiv ℝ a p.1 b) + fderiv ℝ Γ p (b,z) (a p.1) := by
    have he := hΓ.hasFDerivAt.clm_apply (ha.hasFDerivAt.comp p hasFDerivAt_fst)
    exact DFunLike.congr_fun he.fderiv (b,z)
  rw [curvature,curvature,d w hw,d v hv,d _ (differentiableAt_const _),
    d _ (differentiableAt_const _)]
  simp only [lift,lieBracket,fderiv_const_apply,zero_apply,
    map_zero,map_sub,zero_add,sub_zero]
  abel

namespace Patch
variable (C C' : Patch B V f) (u : SmoothSection B V f) (H : RealConnection B V f)
    {x : X} {y : B × V} {s : S}

theorem curvature_eq_zero (hH : Flat H) (hy : y ∈ C.c.target)
    {v w : B → B} (hv : DifferentiableAt ℝ v y.1) (hw : DifferentiableAt ℝ w y.1) :
    curvature (localLift H C.coords) v w y = 0 := by
  rw [curvature_tensor ((C.smooth_lift H hy).differentiableAt (by simp)) hv hw]
  exact C.flat_constant H hH hy _ _

theorem linearized_curvature (hf : IsFlat u H) (hs : u.map s ∈ C.c.source)
    {v w : B → B} {W : B → V}
    (hv : ContDiffAt ℝ 2 v (C.d s)) (hw : ContDiffAt ℝ 2 w (C.d s))
    (hW : ContDiffAt ℝ 2 W (C.d s)) :
    let t := C.d s
    let Γ := localLift H C.coords
    let U := localSection u C.coords
    (∀ (A A' : B × V → V →L[ℝ] V →L[ℝ] V),
      pullback Γ U A v W t = pullback Γ U A' v W t) ∧
    curvature Γ v w (t,U t) = 0 ∧
    (∀ A, pullbackCurvature Γ U A v w W t = -linearize (curvature Γ v w) U t (W t)) ∧
    (Flat H → ∀ A, pullbackCurvature Γ U A v w W t = 0) := by
  have ht : (C.d s,localSection u C.coords (C.d s)) ∈ C.c.target := by
    rw [C.point u hs]
    exact C.c.map_source hs
  have h := flat_section_linearization hf (C.chart_near u hs)
    ((C.smooth_lift H ht).of_le (by simp)) hv hw hW
  refine ⟨h.1,h.2.1,h.2.2.1,fun hH => h.2.2.2 ?_⟩
  have hc : ContinuousAt (fun z : V => (C.d s,z)) (localSection u C.coords (C.d s)) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [hc.eventually (C.c.open_target.eventually_mem ht)] with z hz
  exact C.curvature_eq_zero H hH hz (hv.differentiableAt two_ne_zero) (hw.differentiableAt two_ne_zero)


end Patch
end NonlinearBKNMorphism.Linearization.RealChart
