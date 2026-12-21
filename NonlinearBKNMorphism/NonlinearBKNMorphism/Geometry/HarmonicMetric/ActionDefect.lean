import NonlinearBKNMorphism.Geometry.HarmonicMetric.ModelTranslate

/-!
# The global metric defect and its Jacobian in coordinates

The logarithm of the ratio of two anticanonical metrics is a function
on the fiber. Its coordinate expression supplies the holomorphic
Jacobian required for the mixed curvature calculation.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal
open Filter Subfibrations Coupling.Global Bochner HarmonicMetric.DetMetric RicciGenerator
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℂ,E) 1 Y] (Ω : TwoForm E Y)
  (hΩ : Subfibrations.Hermitian (baseComplex E Y) Ω)

local notation "C" => 𝓘(ℂ,E)
local notation "R" => 𝓘(ℝ,E)


namespace Moment

open private volume_change from NonlinearBKNMorphism.Geometry.HarmonicMetric.ModelTranslate
open private smooth_det from NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalJacobian

def coordinateOperator (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [ChartedSpace E Y] (a : Y → Y) (y : Y) : E →L[ℂ] E := mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) a y

def defect (w : Y → ℝ) (a : Y → Y) (y : Y) : ℝ :=
  logVolume Ω (a y) + logJac (coordinateOperator E a y) + w (a y) - (logVolume Ω y + w y)

variable (w : Y → ℝ) (a : Y → Y) (ha : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) a)

include hΩ ha in
theorem defect_zero
    (hi : ∀ y v w, val Ω (a y) ![D E E a y v,D E E a y w] = val Ω y ![v,w])
    (hw : ∀ y, w (a y) = w y) (y : Y) :
    defect Ω w a y = 0 := by
  have h : logVolume Ω y = logVolume Ω (a y) + logJac (coordinateOperator E a y) :=
    (volume_change Ω hΩ a ha hi y).2
  unfold defect
  rw [← h,hw,sub_self]

include hΩ ha in
theorem defect_chart (hinj : ∀ y, Function.Injective (coordinateOperator E a y))
    (y : Y) (z : E) (hz : z ∈ (chartAt E y).target)
    (hy : a ((chartAt E y).symm z) ∈ (chartAt E y).source) :
    let c := chartAt E y
    let g := c ∘ a ∘ c.symm
    Function.Injective (fderiv ℂ g z) ∧
    modelLog w y Ω (g z) + logJac (fderiv ℂ g z) =
      defect Ω w a (c.symm z) + modelLog w y Ω z := by
  let c := chartAt E y
  let d := chartAt E y
  let g := (chartAt E y) ∘ a ∘ c.symm
  have hg : g z ∈ d.target := d.map_source hy
  have h₁ := (mdifferentiable_chart (I := C) y).symm.mdifferentiableAt hz
  have h₂ := ha (c.symm z)
  have h₃ := (mdifferentiable_chart (I := C) y).mdifferentiableAt hy
  have h₄ := (mdifferentiable_chart (I := C) y).symm.mdifferentiableAt hg
  have hd : MDifferentiableAt C C g z := h₃.comp z (h₂.comp z h₁)
  have he : d.symm ∘ g =ᶠ[𝓝 z] a ∘ c.symm := by
    filter_upwards [(h₂.comp z h₁).continuousAt.eventually (d.open_source.eventually_mem hy)]
      with u hu using d.left_inv hu
  let J := coordinateD c.symm z
  let M := coordinateD d.symm (g z)
  let N := coordinateOperator E a (c.symm z)
  let U := fderiv ℂ g z
  have eq : M.comp U = N.comp J := by
    have h := mfderiv_comp z h₄ hd
    rw [he.mfderiv_eq,mfderiv_comp z h₂ h₁,mfderiv_eq_fderiv] at h
    exact h.symm
  have hJ := chart_injective y hz
  have hM := chart_injective y hg
  have hN := hinj (c.symm z)
  have hU : Function.Injective U := by
    intro v w h
    apply hJ
    apply hN
    change N.comp J v = N.comp J w
    rw [← eq,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h]
  have huv : logJac M + logJac U = logJac N + logJac J := by
    rw [← logJac_comp hM hU,← logJac_comp hN hJ,eq]
  refine ⟨hU,?_⟩
  have hx : c.symm (g z) = a (c.symm z) := c.left_inv hy
  have hm (x : E) : modelLog w y Ω x = logDensity Ω y x + w (c.symm x) := by
    simp only [logDensity,modelLog,add_zero,c]
  change modelLog w y Ω (g z) + logJac U =
      defect Ω w a (c.symm z) + modelLog w y Ω z
  rw [hm,hm,(model_weight Ω hΩ y hg).1,(model_weight Ω hΩ y hz).1]
  change logVolume Ω (c.symm (g z)) + logJac M + w (c.symm (g z)) + logJac U =
    logVolume Ω (a (c.symm z)) + logJac N + w (a (c.symm z)) -
      (logVolume Ω (c.symm z) + w (c.symm z)) +
      (logVolume Ω (c.symm z) + logJac J + w (c.symm z))
  rw [hx]
  linarith

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T]

def jacobian (φ : T × E → E) (u : T × E) : ℂ :=
  LinearMap.det (fderiv ℂ (fun y => φ (u.1,y)) u.2).toLinearMap

theorem jacobian_smooth {φ : T × E → E} {z : T × E} (h : ContDiffAt ℂ ∞ φ z) :
    ContDiffAt ℂ ∞ (jacobian φ) z := by
  let J := ContinuousLinearMap.inr ℂ T E
  have ht : ContDiffAt ℂ ∞ (fun u => LinearMap.det ((fderiv ℂ φ u).comp J).toLinearMap) z :=
    smooth_det fun b => (h.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := J b))
  apply ht.congr_of_eventuallyEq
  filter_upwards [(h.of_le (m := 1) (by simp)).eventually (by simp)] with u hu
  have hp : HasFDerivAt (fun v => (u.1,v)) J u.2 :=
    (hasFDerivAt_const (𝕜 := ℂ) (x := u.2) u.1).prodMk (hasFDerivAt_id (𝕜 := ℂ) u.2)
  have e := ((hu.differentiableAt (by simp)).hasFDerivAt.comp u.2 hp).fderiv
  exact congrArg (fun D : E →L[ℂ] E => LinearMap.det D.toLinearMap) e

end Moment
end NonlinearBKNMorphism.Polarized.Principal
