import NonlinearBKNMorphism.Geometry.HarmonicMetric.ModelDeterminant
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernPower

/-!
# The natural anticanonical line on the model fiber

The holomorphic transition is the determinant of the coordinate
change. In the chart centered at the point this reduces to the
determinant of the inverse coordinate differential. The Hermitian
metric is the volume metric of the model Kähler form.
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

open private underlyingDerivative from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections
open private smooth_det from NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalJacobian

namespace Model

variable (E)

def factor (i x : Y) : ℂ :=
  LinearMap.det (coordinateD (chartAt E i).symm (chartAt E i x)).toLinearMap

def transition (i j x : Y) : ℂ :=
  LinearMap.det (fderiv ℂ ((chartAt E i) ∘ (chartAt E j).symm) (chartAt E j x)).toLinearMap

variable {E} {i j x : Y}

theorem nonzero (hi : x ∈ (chartAt E i).source) : factor E i x ≠ 0 :=
  det_ne_zero (chart_injective i ((chartAt E i).map_source hi))

theorem centered (x : Y) : factor E x x = 1 := by
  let _ := complexAtlasSmooth E Y
  let _ := realAtlasOfComplex E Y
  have hx := mem_chart_source E x
  have he : (coordinateD (chartAt E x).symm (chartAt E x x)).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    have hv := Bochner.Line.Atlas.chart_inverse x x hx v
    rw [Bochner.Line.Atlas.chart_center] at hv
    exact (underlyingDerivative ((mdifferentiable_chart (I := C) x).symm.mdifferentiableAt
       ((chartAt E x).map_source hx)) v).symm.trans hv
  rw [factor,he,LinearMap.det_id]

omit [FiniteDimensional ℂ E] in
theorem factor_transition (hi : x ∈ (chartAt E i).source)
    (hj : x ∈ (chartAt E j).source) :
    factor E i x * transition E i j x = factor E j x := by
  let a := chartAt E i
  let b := chartAt E j
  let g := a ∘ b.symm
  have hb : MDifferentiableAt C C b.symm (b x) :=
    (mdifferentiable_chart (I := C) j).symm.mdifferentiableAt (b.map_source hj)
  have hx : b.symm (b x) ∈ a.source := by rw [b.left_inv hj]; exact hi
  have ha := (mdifferentiable_chart (I := C) i).mdifferentiableAt hx
  have hd : MDifferentiableAt C C g (b x) := ha.comp _ hb
  have h₁ := (mdifferentiable_chart (I := C) i).symm.mdifferentiableAt (a.map_source hx)
  have he : a.symm ∘ g =ᶠ[𝓝 (b x)] b.symm := by
    filter_upwards [hb.continuousAt.eventually (a.open_source.eventually_mem hx)]
      with u hu using a.left_inv hu
  have hh := mfderiv_comp (b x) (show MDifferentiableAt C C a.symm (g (b x)) from h₁) hd
  rw [he.mfderiv_eq,mfderiv_eq_fderiv] at hh
  have ht : g (b x) = a x := congrArg a (b.left_inv hj)
  rw [ht] at hh
  rw [factor,transition,factor,← LinearMap.det_comp]
  exact congrArg LinearMap.det (show
    (coordinateD a.symm (a x)).toLinearMap.comp (fderiv ℂ g (b x)).toLinearMap =
    (coordinateD b.symm (b x)).toLinearMap from LinearMap.ext fun v =>
      (DFunLike.congr_fun hh v).symm)

private theorem hol (hi : x ∈ (chartAt E i).source)
    (hj : x ∈ (chartAt E j).source) :
    MDifferentiableAt C 𝓘(ℂ,ℂ) (transition E i j) x := by
  let _ := complexAtlasSmooth E Y
  let a := chartAt E i
  let b := chartAt E j
  let g := a ∘ b.symm
  have hx : b.symm (b x) ∈ a.source := by rw [b.left_inv hj]; exact hi
  have hg : ContDiffAt ℂ ∞ g (b x) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := C) (x := i)).contMDiffAt (a.open_source.mem_nhds hx)).comp _
        ((contMDiffOn_chart_symm (I := C) (x := j)).contMDiffAt
          (b.open_target.mem_nhds (b.map_source hj))))
  have h : ContDiffAt ℂ ∞ (fun p => LinearMap.det (fderiv ℂ g p).toLinearMap) (b x) :=
    smooth_det fun v => (hg.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := v))
  exact (mdifferentiableAt_iff_differentiableAt.mpr (h.differentiableAt (by simp))).comp x
    ((mdifferentiable_chart (I := C) j).mdifferentiableAt hj)

theorem regular (hi : x ∈ (chartAt E i).source)
    (hj : x ∈ (chartAt E j).source) :
    Bochner.Line.Regular (B := E) (transition E i j) x := by
  have ho := (chartAt E i).open_source.inter (chartAt E j).open_source
  have hs := holomorphic_smoothOn ho (g := transition E i j)
    (fun _ h => (hol h.1 h.2).mdifferentiableWithinAt)
  have hr := smoothAt_of_complex (hs.contMDiffAt (ho.mem_nhds ⟨hi,hj⟩))
  exact ⟨hr,fun v => complexJ_mfderiv (hol hi hj) (hr.mdifferentiableAt (by simp)) v⟩

include hΩ in
private theorem length (hi : x ∈ (chartAt E i).source) :
    Real.exp (logDensity Ω i (chartAt E i x)) =
      Real.exp (logVolume Ω x) * ‖factor E i x‖ ^ 2 := by
  have h := (model_weight Ω hΩ i ((chartAt E i).map_source hi)).1
  rw [(chartAt E i).left_inv hi] at h
  rw [h,Real.exp_add]
  exact congrArg (Real.exp (logVolume Ω x) * ·)
    (Real.exp_log (pow_pos (norm_pos_iff.mpr (nonzero hi)) 2))

def atlas (hΩ : Subfibrations.Hermitian (baseComplex E Y) Ω) : Bochner.Line.Atlas E Y where
  U i := (chartAt E i).source
  opened i := (chartAt E i).open_source
  center i := mem_chart_source _ _
  g := transition E
  reg _ _ _ := regular
  diag i x hi := by
    apply mul_left_cancel₀ (nonzero hi)
    rw [mul_one,factor_transition hi hi]
  cocycle i j k x hi hj hk := by
    apply mul_left_cancel₀ (nonzero hi)
    rw [← mul_assoc,factor_transition hi hj,factor_transition hj hk,factor_transition hi hk]
  h i t := Real.exp (logDensity Ω i (chartAt E i t))
  pos _ _ _ := Real.exp_pos _
  smooth i t ht := by
    let _ := complexAtlasSmooth E Y
    let _ := realAtlasOfComplex E Y
    have hm := (density_smooth Ω hΩ i).contDiffAt ((chartAt E i).open_target.mem_nhds
      ((chartAt E i).map_source ht))
    exact (contMDiffAt_iff_contDiffAt.mpr hm.exp).comp t
      ((contMDiffOn_chart (I := R) (x := i)).contMDiffAt ((chartAt E i).open_source.mem_nhds ht))
  metric i j x hi hj := by
    rw [length Ω hΩ hi,length Ω hΩ hj,← factor_transition hi hj,norm_mul,mul_pow,mul_assoc]

theorem anticanonical (n : ℕ) : Anticanonical ((atlas Ω hΩ).tensorPower n) n := by
  intro j x hx hx'
  change (transition E x j x) ^ n = (factor E j x) ^ n
  have hh := factor_transition (mem_chart_source E x) hx'
  rw [centered,one_mul] at hh
  rw [hh]

end Model
end NonlinearBKNMorphism.Polarized.Principal

