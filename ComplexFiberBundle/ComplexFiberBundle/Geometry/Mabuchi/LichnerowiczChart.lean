import ComplexFiberBundle.Geometry.Mabuchi.BesselLocalData
import ComplexFiberBundle.Geometry.Mabuchi.FrozenMetricBasis
import ComplexFiberBundle.Geometry.Mabuchi.BesselSecondData

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {om : Forms n Y}

open ComplexFiberBundle.Analysis.Elliptic
namespace LocalLich

variable {A : Coord n → Bilinear n} {x : Coord n} {f : Coord n → ℝ}
  {b : Frame n} {W : Idx n → Coord n → Coord n}

def coeff (b : Frame n) (W : Idx n → Coord n → Coord n) (i j : Idx n)
    (z : Coord n) : ℝ := row b j (W i z)

def lower (A : Coord n → Bilinear n) (W : Idx n → Coord n → Coord n) (i : Idx n) :
    Coord n → ℝ := wdiv A (W i)

def applied (b : Frame n) (W : Idx n → Coord n → Coord n) (f : Coord n → ℝ)
    (z : Coord n) : Coord n := ∑ i, fderiv ℝ f z (b i) • W i z

theorem row_expansion (b : Frame n) (L : Covector n) (v : Coord n) :
    L v = ∑ i, row b i v * L (b i) := by
  have h := congrArg L (b.sum_repr v).symm
  simp only [map_sum,map_smul,smul_eq_mul] at h
  exact h

theorem grad_expansion (A : Coord n → Bilinear n) (b : Frame n) (f : Coord n → ℝ) :
    grad A f = applied b (raise A b) f := by
  funext z
  have ht : (fderiv ℝ f z).comp (-J n) =
      ∑ i, fderiv ℝ f z (b i) • (row b i).comp (-J n) := by
    ext v
    rw [sum_apply,ContinuousLinearMap.comp_apply,row_expansion b]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,mul_comm]
  rw [grad,ht,map_sum]
  simp only [map_smul,applied,raise]

theorem ric_expansion (A : Coord n → Bilinear n) (b : Frame n) (f : Coord n → ℝ) :
    (fun z => (A z).inverse (-(curv (logDens A) z (grad A f z)))) =
      applied b (ric A b) f := by
  funext z
  rw [grad_expansion A b]
  simp only [applied,ric,map_sum,map_smul,map_neg,Finset.sum_neg_distrib,smul_neg]

theorem applied_smooth (b : Frame n) (hf : ContDiffAt ℝ ∞ f x)
    (hw : ∀ i, ContDiffAt ℝ ∞ (W i) x) : ContDiffAt ℝ ∞ (applied b W f) x :=
  ContDiffAt.sum fun i _ =>
    (((hf.fderiv_right (by simp)).clm_apply contDiffAt_const).smul (hw i))

theorem div_sum (h : ∀ i, DifferentiableAt ℝ (W i) x) :
    wdiv A (fun z => ∑ i, W i z) x = ∑ i, wdiv A (W i) x := by
  have hd : fderiv ℝ (fun z => ∑ i, W i z) x = ∑ i, fderiv ℝ (W i) x :=
    fderiv_fun_sum (fun i _ => h i)
  rw [wdiv,hd,← trCLM_apply,map_sum,map_sum]
  simp only [wdiv,Finset.sum_add_distrib,trCLM_apply]

theorem div_applied (A : Coord n → Bilinear n) (b : Frame n) (hf : ContDiffAt ℝ ∞ f x)
    (hw : ∀ i, ContDiffAt ℝ ∞ (W i) x) :
    wdiv A (applied b W f) x =
      Bessel.second b (coeff b W) (lower A W) f x := by
  let u := fun i z => fderiv ℝ f z (b i)
  have hdu (i) : ContDiffAt ℝ ∞ (u i) x :=
    (hf.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hu (i) : DifferentiableAt ℝ (u i) x := (hdu i).differentiableAt (by simp)
  have hp (i) := (hw i).differentiableAt (by simp)
  have hd := div_sum (A := A) (W := fun i z => u i z • W i z) fun i => (hu i).smul (hp i)
  refine Eq.trans hd ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [wdiv_mul (hu i) (hp i),add_comm,mul_comm (u i x),row_expansion b]
  rfl

end LocalLich
end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end


noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {om : Forms n Y}

open ComplexFiberBundle.Analysis.Elliptic
namespace LocalLich

variable {A : Coord n → Bilinear n} {x : Coord n} {f : Coord n → ℝ}

theorem scale_sum_div {P Q : Coord n → Coord n}
    (hp : ContDiffAt ℝ ∞ P x) (hq : ContDiffAt ℝ ∞ Q x) :
    2 * wdiv A (fun z => (2:ℝ)⁻¹ • P z + Q z) x =
      wdiv A P x + 2 * wdiv A Q x := by
  have hd := hp.differentiableAt (by simp)
  have hg := hq.differentiableAt (by simp)
  have hk : DifferentiableAt ℝ (fun z => (2:ℝ)⁻¹ • P z) x := hd.const_smul ((2:ℝ)⁻¹)
  have hc := wdiv_mul (A := A) (differentiableAt_const ((2:ℝ)⁻¹)) hd
  rw [wdiv,fderiv_fun_add hk hg,map_add,← trCLM_apply,map_add,trCLM_apply,trCLM_apply]
  simp only [wdiv,(hasFDerivAt_const ((2:ℝ)⁻¹) x (𝕜 := ℝ)).fderiv,zero_apply,add_zero] at hc
  rw [wdiv,wdiv]
  linarith

theorem op_splits (A : Coord n → Bilinear n) (b : Frame n) (f : Coord n → ℝ) :
    op A f =
      wdiv A (fun z => (2:ℝ)⁻¹ • grad A (lap A f) z + applied b (ric A b) f z) := by
  rw [← ric_expansion]
  unfold op
  congr 1
  funext z
  have he : dc (lap A f) z = (2:ℝ)⁻¹ • (fderiv ℝ (lap A f) z).comp (-J n) := by
    ext v
    rw [dc_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,neg_apply,J_apply,map_neg]
    ring
  change (A z).inverse (dc (lap A f) z - _) = _
  simp only [he,map_add,map_smul,map_neg,sub_eq_add_neg,grad]

theorem second_congr {g : Coord n → ℝ} (h : f =ᶠ[𝓝 x] g) (b : Frame n)
    (P : Idx n → Idx n → Coord n → ℝ) (Q : Idx n → Coord n → ℝ) :
    Bessel.second b P Q f x = Bessel.second b P Q g x := by
  unfold Bessel.second
  apply Finset.sum_congr rfl
  intro i _
  have hf : Bessel.jet b [i] f =ᶠ[𝓝 x] Bessel.jet b [i] g := by
    filter_upwards [eventually_eventually_nhds.mpr h] with y hy
    have he : f =ᶠ[𝓝 y] g := hy
    simp only [Bessel.jet,he.fderiv_eq]
  simp only [Bessel.jet] at hf ⊢
  rw [hf.eq_of_nhds,hf.fderiv_eq]

variable (ho : Kahler om)

include ho in
theorem lap_eq (c : Patch n Y) (hx : x ∈ c.dom) (b : Frame n) (hf : ContDiffAt ℝ ∞ f x) :
    lap (om c) f x = Bessel.second b (coeff b (raise (om c) b))
      (lower (om c) (raise (om c) b)) f x := by
  rw [lap,grad_expansion _ b]
  exact div_applied _ b hf (raise_smooth ho c hx b)

include ho in
/-- Twice the positive Lichnerowicz operator is the square of the
scalar Laplacian with a second-order Ricci correction. -/
theorem fourth_eq (c : Patch n Y) (hx : x ∈ c.dom) (b : Frame n) (hf : ContDiff ℝ ∞ f) :
    2 * op (om c) f x = Bessel.fourth b
      (coeff b (raise (om c) b)) (lower (om c) (raise (om c) b))
      (coeff b (ric (om c) b)) (lower (om c) (ric (om c) b)) f x := by
  have hg := raise_smooth ho c hx b
  have hr := ric_smooth ho c hx b
  have hl : ContDiffAt ℝ ∞ (lap (om c) f) x := by
    rw [lap,grad_expansion _ b]
    exact wdiv_smooth (density_log_smooth ho c hx) (applied_smooth b hf.contDiffAt hg)
  have hd : ContDiffAt ℝ ∞ (grad (om c) (lap (om c) f)) x := by
    rw [grad_expansion _ b]
    exact applied_smooth b hl hg
  have he : lap (om c) f =ᶠ[𝓝 x] Bessel.second b (coeff b (raise (om c) b))
      (lower (om c) (raise (om c) b)) f := by
    filter_upwards [c.openDom.mem_nhds hx] with z hz using lap_eq ho c hz b hf.contDiffAt
  rw [op_splits _ b,scale_sum_div hd (applied_smooth b hf.contDiffAt hr),
    div_applied _ b hf.contDiffAt hr,Bessel.fourth]
  exact congrArg (· + 2 * _) ((lap_eq ho c hx b hl).trans (second_congr he b _ _))

include ho in
theorem coeff_identity (c : Patch n Y) (hx : x ∈ c.dom) (b : Frame n)
    (hb : ∀ i j, om c x (b i) (Complex.I • b j) = if i = j then 1 else 0) (i j : Idx n) :
    coeff b (raise (om c) b) i j x = if i = j then 1 else 0 := by
  rw [coeff,raise_at ho c hx b hb]
  change b.repr (b i) j = _
  rw [Module.Basis.repr_self,Finsupp.single_apply]

end LocalLich
end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end


noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {om : Forms n Y}

namespace LocalLich
open scoped ENNReal

variable [BorelSpace Y] (ho : Kahler om)

include ho in
theorem measure_patch (c : Patch n Y) :
    (kahlerVolume om).restrict (c.param '' c.dom) =
      Measure.map c.param (((chartLebesgue n).restrict c.dom).withDensity
        (fun z => ENNReal.ofReal (symplecticDensity (om c z)))) := by
  let ν := (chartLebesgue n).restrict c.dom
  let D := fun z => ENNReal.ofReal (symplecticDensity (om c z))
  have hρ : ContinuousOn (fun z => symplecticDensity (om c z)) c.dom := fun z hz =>
    (smooth_density_at ho c hz).continuousAt.continuousWithinAt
  have hD : AEMeasurable D ν := (hρ.aemeasurable c.openDom.measurableSet).ennreal_ofReal
  have hc : ContinuousOn c.param c.dom := fun z hz =>
    (c.hol z hz).continuousAt.continuousWithinAt
  have hm : AEMeasurable c.param (ν.withDensity D) :=
    (hc.aemeasurable c.openDom.measurableSet).mono_ac (withDensity_absolutelyContinuous ν D)
  change (kahlerVolume om).restrict (c.param '' c.dom) = Measure.map c.param (ν.withDensity D)
  exact (by
    ext S hS
    have he : c.dom ∩ c.param ⁻¹' (S ∩ c.param '' c.dom) = c.param ⁻¹' S ∩ c.dom := by
      ext z
      exact ⟨fun hz => ⟨hz.2.1,hz.1⟩,fun hz => ⟨hz.2,hz.1,mem_image_of_mem _ hz.2⟩⟩
    rw [Measure.restrict_apply hS,
      volume_in_chart ho c (hS.inter c.openImage.measurableSet) inter_subset_right,he,
      Measure.map_apply_of_aemeasurable hm hS, withDensity_apply']
    unfold ν
    rw [Measure.restrict_restrict' c.openDom.measurableSet])

def weighted (om : Forms n Y) (c : Patch n Y) (u : Y → ℝ) (z : Coord n) : ℝ :=
  u (c.param z) * symplecticDensity (om c z) / 2

include ho in
theorem weighted_memLp {u : Y → ℝ} (hu : Measurable u) (hu₂ : MemLp u 2 (kahlerVolume om))
    (c : Patch n Y) {U : Set (Coord n)} (hU : MeasurableSet U) (hs : U ⊆ c.dom)
    {C : ℝ} (hb : ∀ x ∈ U, symplecticDensity (om c x) ≤ C) :
    MemLp (U.indicator (weighted om c u)) 2 (chartLebesgue n) := by
  let ν := (chartLebesgue n).restrict c.dom
  let ρ := fun z => symplecticDensity (om c z)
  let D := fun z => ENNReal.ofReal (ρ z)
  have hρ : ContinuousOn ρ c.dom := fun z hz =>
    (smooth_density_at ho c hz).continuousAt.continuousWithinAt
  have hρm : AEMeasurable ρ ν := hρ.aemeasurable c.openDom.measurableSet
  have hD : AEMeasurable D ν := hρm.ennreal_ofReal
  have hc : ContinuousOn c.param c.dom := fun z hz =>
    (c.hol z hz).continuousAt.continuousWithinAt
  have hcm : AEMeasurable c.param ν := hc.aemeasurable c.openDom.measurableSet
  have hm : AEMeasurable c.param (ν.withDensity D) :=
    hcm.mono_ac (withDensity_absolutelyContinuous ν D)
  have hs₂ := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu₂
  have hmap := hs₂.restrict (s := c.param '' c.dom)
  rw [measure_patch ho c] at hmap
  have hI := (integrable_withDensity_iff_integrable_smul₀' hD
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp (hmap.comp_aemeasurable hm)
  have hJ : Integrable (fun x => ρ x * (u (c.param x)) ^ 2) ν := by
    apply hI.congr
    filter_upwards [ae_restrict_mem c.openDom.measurableSet] with z hz
    simp only [Function.comp_apply,D,ρ,ENNReal.toReal_ofReal (density_pos_at ho c hz).le,
      smul_eq_mul]
  have hsub : (chartLebesgue n).restrict U ≤ ν := Measure.restrict_mono hs le_rfl
  have hρu : AEStronglyMeasurable ρ ((chartLebesgue n).restrict U) :=
    hρm.aestronglyMeasurable.mono_measure hsub
  have hbound : ∀ᵐ z ∂(chartLebesgue n).restrict U, ‖ρ z‖ ≤ C := by
    filter_upwards [ae_restrict_mem hU] with z hz
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < ρ z from density_pos_at ho c (hs hz))]
    exact hb z hz
  have hW : AEStronglyMeasurable (weighted om c u) ((chartLebesgue n).restrict U) :=
    by
      have he : weighted om c u = (u ∘ c.param) * ρ * (fun _ => (2:ℝ)⁻¹) := by
        funext z
        simp only [weighted,div_eq_mul_inv,ρ,Function.comp_apply,Pi.mul_apply]
      rw [he]
      exact (((hu.comp_aemeasurable hcm).aestronglyMeasurable.mono_measure hsub).mul hρu).mul
        aestronglyMeasurable_const
  rw [memLp_indicator_iff_restrict hU.nullMeasurableSet,memLp_two_iff_integrable_sq hW]
  apply (((hJ.mono_measure hsub).bdd_mul hρu hbound).div_const 4).congr
  filter_upwards with z
  simp only [weighted,ρ]
  ring

end LocalLich
end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end


noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {om : Forms n Y}

open ComplexFiberBundle.Analysis.Elliptic
namespace LocalLich
variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  (ho : Kahler om) {u : Y → ℝ}

theorem fourth_equation (hu : Measurable u) (h : WeakKernel ho u)
    (c : Patch n Y) {U : Set (Coord n)} (hU : IsOpen U) (hs : U ⊆ c.dom) (b : Frame n)
    (f : Coord n → ℝ) (hf : Bessel.TestOn U f) :
    (∫ z in U, U.indicator (weighted om c u) z * Bessel.fourth b
      (coeff b (raise (om c) b)) (lower (om c) (raise (om c) b))
      (coeff b (ric (om c) b)) (lower (om c) (ric (om c) b)) f z ∂chartLebesgue n) = 0 := by
  let F := fun z => u (c.param z) * (symplecticDensity (om c z) * op (om c) f z)
  have he : (∫ z in c.dom, F z ∂chartLebesgue n) = 0 :=
    distributional_equation ho hu h c ⟨hf.1.1,hf.1.2,hf.2.trans hs⟩
  have hz (z : Coord n) (hz : z ∉ U) : F z = 0 := by
    have h0 : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hf.2 h))
    simp only [F,op_congr h0,op_zero,mul_zero]
  have hF : (∫ z in U, F z ∂chartLebesgue n) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z (hn : z ∉ c.dom) => hz z (fun h => hn (hs h)))]
    exact he
  refine Eq.trans ?_ hF
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
  rw [indicator_of_mem hz,← fourth_eq ho c (hs hz) b hf.1.1]
  simp only [weighted,F]
  ring

omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
include ho in
theorem smooth_coefficients (c : Patch n Y) {U : Set (Coord n)} (hs : U ⊆ c.dom)
    (b : Frame n) (W : Idx n → Coord n → Coord n)
    (hw : ∀ {x}, x ∈ c.dom → ∀ i, ContDiffAt ℝ ∞ (W i) x) :
    (∀ i j, ContDiffOn ℝ ∞ (coeff b W i j) U) ∧
    (∀ i, ContDiffOn ℝ ∞ (lower (om c) W i) U) := by
  constructor
  · intro i j z hz
    exact ((row b j).contDiff.contDiffAt.comp z (hw (hs hz) i)).contDiffWithinAt
  · intro i z hz
    exact (wdiv_smooth (density_log_smooth ho c (hs hz))
      (hw (hs hz) i)).contDiffWithinAt

omit [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
include ho in
theorem recover_scalar (c : Patch n Y) {U V : Set (Coord n)} (hs : U ⊆ c.dom)
    (hv : IsOpen V) (hvu : V ⊆ U) {g : Coord n → ℝ} (hg : ContDiff ℝ ∞ g)
    (he : U.indicator (weighted om c u) =ᵐ[(chartLebesgue n).restrict V] g) :
    ∃ f : Coord n → ℝ, ContDiffOn ℝ ∞ f V ∧
      u ∘ c.param =ᵐ[(chartLebesgue n).restrict V] f := by
  let f := fun z => 2 * g z / symplecticDensity (om c z)
  have hpos (x) (hx : x ∈ V) := density_pos_at ho c (hs (hvu hx))
  refine ⟨f,fun z hz => ?_,?_⟩
  · exact ((contDiffAt_const.mul hg.contDiffAt).div (smooth_density_at ho c (hs (hvu hz)))
      (hpos z hz).ne').contDiffWithinAt
  · filter_upwards [he,ae_restrict_mem hv.measurableSet] with z he' hz
    rw [indicator_of_mem (hvu hz)] at he'
    simp only [Function.comp_apply,f,← he',weighted]
    apply (eq_div_iff (hpos z hz).ne').2
    ring

/-- The local data needed for a constant-principal-part estimate. The
operator, the normalization at the point and its localized distributional
equation are all derived from the Kähler form and the global annihilator. -/
theorem local_data (hu : Measurable u) (hu₂ : MemLp u 2 (kahlerVolume om))
    (h : WeakKernel ho u) (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
    ∃ (U : Set (Coord n)) (b : Frame n) (P : Idx n → Idx n → Coord n → ℝ)
      (Q : Idx n → Coord n → ℝ) (R : Idx n → Idx n → Coord n → ℝ)
      (S : Idx n → Coord n → ℝ),
      IsOpen U ∧ x ∈ U ∧ U ⊆ c.dom ∧
      (∀ i j, ContDiffOn ℝ ∞ (P i j) U) ∧ (∀ i, ContDiffOn ℝ ∞ (Q i) U) ∧
      (∀ i j, ContDiffOn ℝ ∞ (R i j) U) ∧ (∀ i, ContDiffOn ℝ ∞ (S i) U) ∧
      (∀ i j, P i j x = if i = j then 1 else 0) ∧
      MemLp (U.indicator (weighted om c u)) 2 (chartLebesgue n) ∧
      ∀ f, Bessel.TestOn U f → (∫ z in U, U.indicator (weighted om c u) z *
        Bessel.fourth b P Q R S f z ∂chartLebesgue n) = 0 := by
  obtain ⟨b,hb⟩ := orthonormal_at ho c hx
  let ρ := fun z => symplecticDensity (om c z)
  have hh : ∀ᶠ z in 𝓝 x, ρ z < ρ x + 1 :=
    (smooth_density_at ho c hx).continuousAt.tendsto
      (gt_mem_nhds (show ρ x < ρ x + 1 by linarith))
  obtain ⟨U,hU,hopen,hxU⟩ := mem_nhds_iff.mp
    (inter_mem (c.openDom.mem_nhds hx) hh)
  have hs : U ⊆ c.dom := fun _ h => (hU h).1
  have hp := smooth_coefficients ho c hs b (raise (om c) b)
    (fun h => raise_smooth ho c h b)
  have hr := smooth_coefficients ho c hs b (ric (om c) b)
    (fun h => ric_smooth ho c h b)
  exact ⟨U,b,_,_,_,_,hopen,hxU,hs,hp.1,hp.2,hr.1,hr.2,coeff_identity ho c hx b hb,
    weighted_memLp ho hu hu₂ c hopen.measurableSet hs (C := ρ x + 1)
      (fun _ h => le_of_lt (hU h).2),fourth_equation ho hu h c hopen hs b⟩

end LocalLich
end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
