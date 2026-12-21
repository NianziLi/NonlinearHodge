import NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionCurvature
import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume
import NonlinearBKNMorphism.Geometry.Coupling.GlobalMinimal

/-!
# Reading the model anticanonical metric in holomorphic frames

The logarithm of the ratio of an arbitrary polarizing metric to the
Kähler volume metric is a smooth function. The normalization is the
one for the root metric on the anticanonical line.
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

open private tangentHermitian from NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume
open private underlyingDerivative from
  NonlinearBKNMorphism.Geometry.KahlerFibrations.EqualityOfInducedConnections

def pair (y : Y) (a b : E) : ℂ :=
  ⟨val Ω y ![a,Complex.I • b],val Ω y ![a,b]⟩

def logVolume (y : Y) : ℝ := Real.log (weight (pair Ω y))

def coordinateD (φ : E → Y) (x : E) : E →L[ℂ] E := mfderiv C C φ x

/-- In the determinant frame of chart j, the scalar transition to the
frame centered at x is the nth power of the vertical Jacobian. -/
def Anticanonical (H : Bochner.Line.Atlas E Y) (n : ℕ) : Prop :=
  ∀ j x, x ∈ H.U j → x ∈ (chartAt E j).source →
    H.g x j x = (LinearMap.det (coordinateD (chartAt E j).symm (chartAt E j x)).toLinearMap)^n

def correction (H : Bochner.Line.Atlas E Y) (n : ℕ) (y : Y) : ℝ :=
  (n : ℝ)⁻¹ * H.logWeight y y - logVolume Ω y

include hΩ in
private theorem metric (y : Y) (a b : E) :
    (tangentHermitian Ω hΩ y).form a b = pair Ω y a b := by
  change (val Ω y ![a,Complex.I • b] : ℂ) + (val Ω y ![a,b] : ℂ) * Complex.I = _
  apply Complex.ext <;> simp [pair]

variable (y : Y) {z : E} (hz : z ∈ (chartAt E y).target)

omit [FiniteDimensional ℂ E] in
include hz in
theorem chart_injective : Function.Injective (coordinateD (chartAt E y).symm z) := by
  let c := chartAt E y
  have he : c ∘ c.symm =ᶠ[𝓝 z] id := by
    filter_upwards [c.open_target.mem_nhds hz] with t ht using c.right_inv ht
  have h := mfderiv_comp z ((mdifferentiable_chart (I := C) y).mdifferentiableAt
    (c.map_target hz)) ((mdifferentiable_chart (I := C) y).symm.mdifferentiableAt hz)
  rw [he.mfderiv_eq,mfderiv_id] at h
  exact Function.LeftInverse.injective (g := (show E →L[ℂ] E from mfderiv C C c (c.symm z)))
    (fun v => (DFunLike.congr_fun h v).symm)

def logDensity (y : Y) (z : E) : ℝ := modelLog (fun _ => 0) y Ω z

include hΩ hz in
theorem model_weight :
    logDensity Ω y z = logVolume Ω ((chartAt E y).symm z) +
        logJac (coordinateD (chartAt E y).symm z) ∧
    0 < weight (fun a b => ⟨modelOmega y Ω z a (Complex.I • b),modelOmega y Ω z a b⟩) := by
  let c := chartAt E y
  let M := coordinateD c.symm z
  have hd (a : E) : D E E c.symm z a = M a :=
    underlyingDerivative ((mdifferentiable_chart (I := C) y).symm.mdifferentiableAt hz) a
  have hm (a b : E) : (tangentHermitian Ω hΩ (c.symm z)).form (M a) (M b) =
      ⟨modelOmega y Ω z a (Complex.I • b),modelOmega y Ω z a b⟩ := by
    rw [metric]
    simp only [pair,modelOmega,show (chartAt E y) = c from rfl,hd,map_smul]
  have h := log_weight (tangentHermitian Ω hΩ (c.symm z)) (A := M) (chart_injective y hz)
  have h' := pull_weight_pos (tangentHermitian Ω hΩ (c.symm z)) (A := M) (chart_injective y hz)
  simp_rw [hm] at h h'
  simp_rw [metric Ω hΩ] at h
  exact ⟨by simpa only [logDensity,modelLog,add_zero] using! h,h'⟩

include hΩ in
theorem density_smooth : ContDiffOn ℝ ∞ (logDensity Ω y) (chartAt E y).target := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans («R» := ℝ) ℂ E
  let _ := complexAtlasSmooth E Y
  let _ := realAtlasOfComplex E Y
  intro z hz
  have h := (regularity_plot hΩ.1 (chartAt E y).open_target (p := (chartAt E y).symm)
    contMDiffOn_chart_symm).1.contDiffAt ((chartAt E y).open_target.mem_nhds hz)
  have hv (a b : E) : ContDiffAt ℝ ∞ (fun z => modelOmega y Ω z a b) z := by
    refine ((ContinuousAlternatingMap.apply ℝ E ℝ ![a,b]).contDiff.contDiffAt.comp z h).congr_of_eventuallyEq ?_
    filter_upwards with p
    let J := D E E (chartAt E y).symm p
    have he : ![J a,J b] = J ∘ ![a,b] := by funext l; fin_cases l <;> rfl
    exact congrArg (val Ω ((chartAt E y).symm p)) he
  let P (t : E) (a b : E) : ℂ := ⟨modelOmega y Ω t a (Complex.I • b),modelOmega y Ω t a b⟩
  have hp (a b : E) : ContDiffAt ℝ ∞ (fun t => P t a b) z := by
    have e : (fun t => P t a b) = fun t =>
        (modelOmega y Ω t a (Complex.I • b) : ℂ) + (modelOmega y Ω t a b : ℂ) * Complex.I := by
      funext t
      apply Complex.ext <;> simp [P]
    rw [e]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (hv _ _)).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp z (hv _ _)).mul contDiffAt_const)
  exact (((weight_smooth hp).log (model_weight Ω hΩ y hz).2.ne').add contDiffAt_const).contDiffWithinAt

variable (H : Bochner.Line.Atlas E Y) {n : ℕ} (hn : 0 < n) (hA : Anticanonical H n)

include hΩ hn hA hz in
theorem model_read (hx : (chartAt E y).symm z ∈ H.U y) :
    modelLog (correction Ω H n) y Ω z = (n : ℝ)⁻¹ * H.logWeight y ((chartAt E y).symm z) := by
  let c := chartAt E y
  let x := c.symm z
  have hg := hA y x hx (c.map_target hz)
  rw [show chartAt E y x = z from c.right_inv hz] at hg
  have hw : H.logWeight y x = H.logWeight x x +
      (n : ℝ) * logJac (coordinateD c.symm z) := by
    simp only [Line.Atlas.logWeight, Function.comp_apply]
    rw [H.metric x y x (H.center x) hx,hg,norm_pow,← pow_mul,mul_comm n,pow_mul,
      Real.log_mul (H.pos x x (H.center x)).ne'
        (pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (det_ne_zero
          (chart_injective y hz))))),Real.log_pow]
    rfl
  have hs := (model_weight Ω hΩ y hz).1
  simp only [logDensity,modelLog,add_zero] at hs
  rw [modelLog,hs,correction,hw]
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring


include hΩ hn hA in
theorem correction_smooth : ContMDiff R 𝓘(ℝ,ℝ) ∞ (correction Ω H n) := by
  let _ := complexAtlasSmooth E Y
  let _ := realAtlasOfComplex E Y
  intro y
  let c := chartAt E y
  have hy : y ∈ c.source := mem_chart_source _ _
  have ht := c.map_source hy
  have hx : c.symm (c y) ∈ H.U y := by rw [c.left_inv hy]; exact H.center y
  have hm : ContDiffAt ℝ ∞ (correction Ω H n ∘ c.symm) (c y) := by
    refine (((H.chart_log y ht hx).const_smul (n : ℝ)⁻¹).sub
      ((density_smooth Ω hΩ y).contDiffAt (c.open_target.mem_nhds ht))).congr_of_eventuallyEq ?_
    filter_upwards [c.open_target.eventually_mem ht,(c.symm.continuousAt ht).eventually
      ((H.opened y).eventually_mem hx)] with z hz hx'
    have h := model_read Ω hΩ y hz H hn hA hx'
    unfold modelLog at h
    change correction Ω H n (c.symm z) = (n : ℝ)⁻¹ * H.logWeight y (c.symm z) - logDensity Ω y z
    simp only [logDensity,modelLog,add_zero]
    exact eq_sub_of_add_eq' h
  have hd : ContMDiffAt R R ∞ c y := contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy)
  refine ((contMDiffAt_iff_contDiffAt.mpr hm).comp y hd).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.eventually_mem hy] with p hp
  simp only [Function.comp_apply,c.left_inv hp]

end NonlinearBKNMorphism.Polarized.Principal
