import ComplexFiberBundle.Geometry.Mabuchi.IntegratedDivergence
import ComplexFiberBundle.Geometry.Mabuchi.PotentialVolume
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKTraceDivergence
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKConservation
import ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeComparison

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.Mabuchi.Delta

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {v f : Y → ℝ}

open private gradPair from ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeLieDerivative

/-- The Hamiltonian vector field of v/2 in the convention ι_Z Ω = -dv/2. -/
abbrev ZField (Ω : Forms n Y) (v : Y → ℝ) (c : Patch n Y) (x : Coord n) : Coord n :=
  J n ((1/2:ℝ) • field Ω v c x)

theorem ZField_contraction (hΩ : Kahler Ω) (v : Y → ℝ) (c : Patch n Y)
    {x : Coord n} (hx : x ∈ c.dom) :
    Ω c x (ZField Ω v c x) = (-(1/2:ℝ)) • fderiv ℝ (v ∘ c.param) x := by
  have h := (hΩ.1 c).2.2 x hx
  have hg := gradPair (Ω c) (v ∘ c.param) h.2.2.1
  apply ContinuousLinearMap.ext
  intro w
  have he := h.2.1 (field Ω v c x) (Complex.I • w)
  rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg] at he
  rw [ZField,map_smul,map_smul,smul_apply,
    smul_apply,← hg,metricOf_apply,smul_eq_mul,smul_eq_mul,J_apply]
  rw [← he,neg_mul,mul_neg,neg_neg]

theorem ZField_smooth (hΩ : Kahler Ω) (hv : SmoothPotential (n := n) v)
    (c : Patch n Y) : ContDiffOn ℝ ∞ (ZField Ω v c) c.dom := by
  intro x hx
  let V := fun y => (-(1/2:ℝ)) • fderiv ℝ (v ∘ c.param) y
  have hn := c.openDom.mem_nhds hx
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (v ∘ c.param)) x :=
    ((hv.2 c).contDiffAt hn).fderiv_right (by simp)
  have hp : ContDiffAt ℝ ∞ V x := hd.const_smul (-(1/2:ℝ))
  apply ContDiffAt.contDiffWithinAt
  refine smoothSolution ((hΩ.1 c).1.contDiffAt hn) hp ?_ ?_
  · filter_upwards [hn] with y hy using (good_in_chart hΩ c hy).2
  · filter_upwards [hn] with y hy using ZField_contraction hΩ v c hy

theorem ZField_law (hΩ : Kahler Ω) (hv : SmoothPotential (n := n) v) :
    PoissonFieldLaw (ZField Ω v) := by
  intro c d x g hx hy hg he
  let P := fderiv ℝ g x
  have ht (a b : Coord n) : Ω c x a b = Ω d (g x) (P a) (P b) :=
    hΩ.2 c d x g hx hy hg he a b
  have hi : Function.Injective P := by
    intro a b hab
    apply pairInjective (good_in_chart hΩ c hx).2
    apply ContinuousLinearMap.ext
    intro w
    rw [ht a w,ht b w,hab]
  have hs : Function.Surjective P := ontoEnd P.toLinearMap hi
  have hu : DifferentiableAt ℝ (v ∘ d.param) (g x) :=
    ((hv.2 d).contDiffAt (d.openDom.mem_nhds hy)).differentiableAt (by simp)
  have hcomp : fderiv ℝ (v ∘ c.param) x =
      (fderiv ℝ (v ∘ d.param) (g x)).comp P := by
    apply HasFDerivAt.fderiv
    apply (hu.hasFDerivAt.comp x (hg.restrictScalars ℝ).hasFDerivAt).congr_of_eventuallyEq
    exact he.mono fun z hz => congrArg v hz
  apply pairInjective (good_in_chart hΩ d hy).2
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨a,rfl⟩ := hs w
  rw [← ht,ZField_contraction hΩ v c hx,ZField_contraction hΩ v d hy,hcomp]
  rfl

/-- The Hamiltonian field has zero divergence against the Kähler density.
Its contraction with Ω is closed by symmetry of the real Hessian. -/
theorem wdiv_Z_zero (hΩ : Kahler Ω) (hv : SmoothPotential (n := n) v)
    (c : Patch n Y) {x : Coord n} (hx : x ∈ c.dom) :
    wdiv (Ω c) (ZField Ω v c) x = 0 := by
  have hn := c.openDom.mem_nhds hx
  have hs := (hv.2 c).contDiffAt hn
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (v ∘ c.param)) x := hs.fderiv_right (by simp)
  have he : (fun y => Ω c y (ZField Ω v c y)) =ᶠ[𝓝 x]
      fun y => (-(1/2:ℝ)) • fderiv ℝ (v ∘ c.param) y := by
    filter_upwards [hn] with y hy using ZField_contraction hΩ v c hy
  have hz : localExterior (fun y => Ω c y (ZField Ω v c y)) x = 0 := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    rw [localExterior,altJet_apply,he.fderiv_eq,
      fderiv_fun_const_smul (hd.differentiableAt (by simp))]
    simp only [smul_apply,hs.isSymmSndFDerivAt (by simp) a b,sub_self,
      zero_apply]
  rw [wdiv_trace hΩ c hx ((ZField_smooth hΩ hv c).contDiffAt hn),hz]
  simp [traceA]

/-- Half the real gradient contracts with Ω to give dᶜ f, with the
normalization dᶜ f = -df ∘ J / 2. -/
theorem half_field_contraction (hΩ : Kahler Ω) (f : Y → ℝ)
    (c : Patch n Y) {x : Coord n} (hx : x ∈ c.dom) :
    Ω c x ((1/2:ℝ) • field Ω f c x) = dc (f ∘ c.param) x := by
  have h := gradPair (Ω c) (f ∘ c.param) ((hΩ.1 c).2.2 x hx).2.2.1
  apply ContinuousLinearMap.ext
  intro w
  rw [map_smul,smul_apply,smul_eq_mul,dc_apply,← h,metricOf_apply,
    smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
  change (1/2:ℝ) * Ω c x (field Ω f c x) w = -(-(Ω c x (field Ω f c x) w)) / 2
  ring

theorem half_field_smooth (hΩ : Kahler Ω) (hf : SmoothPotential (n := n) f)
    (c : Patch n Y) : ContDiffOn ℝ ∞ (fun y => (1/2:ℝ) • field Ω f c y) c.dom := by
  intro x hx
  have hn := c.openDom.mem_nhds hx
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (f ∘ c.param)) x :=
    ((hf.2 c).contDiffAt hn).fderiv_right (by simp)
  have hp : ContDiffAt ℝ ∞ (dc (f ∘ c.param)) x :=
    (contDiffAt_const (c := -(2:ℝ)⁻¹)).smul (hd.clm_comp (contDiffAt_const (c := J n)))
  apply ContDiffAt.contDiffWithinAt
  refine smoothSolution ((hΩ.1 c).1.contDiffAt hn) hp ?_ ?_
  · filter_upwards [hn] with y hy using (good_in_chart hΩ c hy).2
  · filter_upwards [hn] with y hy using half_field_contraction hΩ f c hy

/-- The weighted real divergence of half the gradient is the complex trace
of the complex Hessian of the potential. -/
theorem wdiv_half_field (hΩ : Kahler Ω) (hf : SmoothPotential (n := n) f)
    (c : Patch n Y) {x : Coord n} (hx : x ∈ c.dom) :
    wdiv (Ω c) (fun y => (1/2:ℝ) • field Ω f c y) x =
      traceA (Ω c x) (curv (f ∘ c.param) x) := by
  have hn := c.openDom.mem_nhds hx
  have he : (fun y => Ω c y ((1/2:ℝ) • field Ω f c y)) =ᶠ[𝓝 x]
      dc (f ∘ c.param) := by
    filter_upwards [hn] with y hy using half_field_contraction hΩ f c hy
  rw [wdiv_trace hΩ c hx ((half_field_smooth hΩ hf c).contDiffAt hn),
    ← dc_exterior ((hf.2 c).contDiffAt hn),localExterior,localExterior,he.fderiv_eq]

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

/-- Differentiate a scalar along the Hamiltonian field, using one chosen
chart at each point. The value agrees with the formula in every chart. -/
def Z (Ω : Forms n Y) (v f : Y → ℝ) (y : Y) : ℝ :=
  let c := selectedChart n y
  let x := reader c y
  fderiv ℝ (f ∘ c.param) x (ZField Ω v c x)

theorem Z_chart (hΩ : Kahler Ω) (hv : SmoothPotential (n := n) v)
    (hf : SmoothPotential (n := n) f) (c : Patch n Y) {x : Coord n} (hx : x ∈ c.dom) :
    Z Ω v f (c.param x) = fderiv ℝ (f ∘ c.param) x (ZField Ω v c x) := by
  let d := selectedChart n (c.param x)
  have hm : c.param x ∈ chartSet d := selected_mem _
  let g := changeParam c d
  obtain ⟨hy,hg,he⟩ := transition_data c d hx hm
  have hd : DifferentiableAt ℝ (f ∘ d.param) (g x) :=
    ((hf.2 d).contDiffAt (d.openDom.mem_nhds hy)).differentiableAt (by simp)
  have hcomp : fderiv ℝ (f ∘ c.param) x =
      (fderiv ℝ (f ∘ d.param) (g x)).comp (fderiv ℝ g x) := by
    apply HasFDerivAt.fderiv
    apply (hd.hasFDerivAt.comp x (hg.restrictScalars ℝ).hasFDerivAt).congr_of_eventuallyEq
    exact he.mono fun z hz => congrArg f hz
  change fderiv ℝ (f ∘ d.param) (g x) (ZField Ω v d (g x)) = _
  rw [hcomp,ContinuousLinearMap.comp_apply,ZField_law hΩ hv c d x g hx hy hg he]

theorem Z_smooth (hΩ : Kahler Ω) (hv : SmoothPotential (n := n) v)
    (hf : SmoothPotential (n := n) f) : SmoothPotential (n := n) (Z Ω v f) := by
  apply (smoothPotential_iff_chartwise _).2
  intro c x hx
  have hn := c.openDom.mem_nhds hx
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (f ∘ c.param)) x :=
    ((hf.2 c).contDiffAt hn).fderiv_right (by simp)
  have hs := (ZField_smooth hΩ hv c).contDiffAt hn
  apply ContDiffAt.contDiffWithinAt
  apply (hd.clm_apply hs).congr_of_eventuallyEq
  filter_upwards [hn] with y hy using Z_chart hΩ hv hf c hy

variable [CompactSpace Y] [T2Space Y]

/-- Apply the divergence integral to the globally defined field f Z. -/
theorem integral_Z_zero (hΩ : Kahler Ω) (hv : SmoothPotential (n := n) v)
    (hf : SmoothPotential (n := n) f) :
    (∫ y, Z Ω v f y ∂Orbit.volumeOf Ω) = 0 := by
  let U := fun (c : Patch n Y) z => (f ∘ c.param) z • ZField Ω v c z
  have hl : PoissonFieldLaw U := by
    intro c d x g hx hy hg he
    change fderiv ℝ g x (f (c.param x) • ZField Ω v c x) =
      f (d.param (g x)) • ZField Ω v d (g x)
    rw [map_smul,he.self_of_nhds,ZField_law hΩ hv c d x g hx hy hg he]
  have hu (c : Patch n Y) : ContDiffOn ℝ ∞ (U c) c.dom :=
    (hf.2 c).smul (ZField_smooth hΩ hv c)
  rw [VolumeComparison.volumeOf_eq_dV hΩ,dV_eq_kahlerVolume hΩ]
  apply integral_wdiv hΩ hl hu (Z_smooth hΩ hv hf).1
  intro c x hx
  have hn := c.openDom.mem_nhds hx
  have hd := ((hf.2 c).contDiffAt hn).differentiableAt (by simp)
  have hs := ((ZField_smooth hΩ hv c).contDiffAt hn).differentiableAt (by simp)
  rw [Z_chart hΩ hv hf c hx,show U c = fun z => (f ∘ c.param) z • ZField Ω v c z from rfl,
    wdiv_mul hd hs,wdiv_Z_zero hΩ hv c hx,mul_zero,zero_add]

/-- In particular the integral of the second Hamiltonian derivative vanishes. -/
theorem integral_ZZ_zero (hΩ : Kahler Ω) (hv : SmoothPotential (n := n) v)
    (hf : SmoothPotential (n := n) f) :
    (∫ y, Z Ω v (Z Ω v f) y ∂Orbit.volumeOf Ω) = 0 :=
  integral_Z_zero hΩ hv (Z_smooth hΩ hv hf)

end ComplexFiberBundle.Geometry.Mabuchi.Delta
end
