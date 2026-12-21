import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKTraceDivergence

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}


variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

def trCLM (n : ℕ) : EndR n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := rTrace
    map_add' := by
      intro A B
      simp only [rTrace,add_apply,map_add,Finset.sum_add_distrib]
    map_smul' := by
      intro s A
      simp only [rTrace,smul_apply,map_smul,smul_eq_mul,RingHom.id_apply,
        Finset.mul_sum]
  }

theorem trCLM_apply (B : EndR n) : trCLM n B = rTrace B := rfl

variable {A : Coord n → Bilinear n} {W : Coord n → Coord n} {x : Coord n}

theorem wdiv_smooth (ha : ContDiffAt ℝ ∞ (logDens A) x) (hw : ContDiffAt ℝ ∞ W x) :
    ContDiffAt ℝ ∞ (wdiv A W) x :=
  ((trCLM n).contDiff.contDiffAt.comp x (hw.fderiv_right (by simp))).add
    ((ha.fderiv_right (by simp)).clm_apply hw)

private theorem wdivD (ha : ContDiffAt ℝ ∞ (logDens A) x)
    (hw : ContDiffAt ℝ ∞ W x) (L : EndR n) (v : Coord n) :
    fderiv ℝ (wdiv A (fun z => L (W z))) x v =
      rTrace (L.comp (fderiv ℝ (fderiv ℝ W) x v)) +
      (fderiv ℝ (logDens A) x (L (fderiv ℝ W x v)) +
        fderiv ℝ (fderiv ℝ (logDens A)) x v (L (W x))) := by
  have hg : (fun z => fderiv ℝ (fun y => L (W y)) z) =ᶠ[𝓝 x]
      fun z => L.comp (fderiv ℝ W z) := by
    filter_upwards [(hw.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with z hz
    exact (L.hasFDerivAt.comp z (hz.differentiableAt (by simp)).hasFDerivAt).fderiv
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ W) x := hw.fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (logDens A)) x := ha.fderiv_right (by simp)
  have h3 := (hasFDerivAt_const L x (𝕜 := ℝ)).clm_comp
    (h1.differentiableAt (by simp)).hasFDerivAt
  have h4 := ((trCLM n).hasFDerivAt.comp x h3).congr_of_eventuallyEq
    (show (fun z => rTrace (fderiv ℝ (fun y => L (W y)) z)) =ᶠ[𝓝 x] _ from
      hg.mono fun z hz => congrArg rTrace hz)
  have h5 := (h2.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (L.hasFDerivAt.comp x (hw.differentiableAt (by simp)).hasFDerivAt)
  unfold wdiv
  have he := (h4.add h5).fderiv
  simp only [Pi.add_def,Function.comp_def] at he
  rw [he]
  simp [trCLM_apply]


theorem anti_smooth (hw : ContDiffAt ℝ ∞ W x) :
    ContDiffAt ℝ ∞ (fun z => antiPart (fderiv ℝ W z)) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ W) x := hw.fderiv_right (by simp)
  have hJ : ContDiffAt ℝ ∞ (fun _ : Coord n => J n) x := contDiffAt_const
  exact (contDiffAt_const (c := (2:ℝ)⁻¹)).smul
    (hd.add ((hJ.clm_comp hd).clm_comp hJ))

private theorem antiD (hw : ContDiffAt ℝ ∞ W x) (v : Coord n) :
    fderiv ℝ (fun z => antiPart (fderiv ℝ W z) v) x =
      (2:ℝ)⁻¹ • (fderiv ℝ (fderiv ℝ W) x v + (J n).comp
        (fderiv ℝ (fderiv ℝ W) x (J n v))) := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ W) x := hw.fderiv_right (by simp)
  have h1 (w : Coord n) := (hd.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const w x (𝕜 := ℝ))
  have h := ((h1 v).add ((J n).hasFDerivAt.comp x (h1 (J n v)))).const_smul ((2:ℝ)⁻¹)
  refine h.fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro w
  simp only [smul_apply,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,zero_apply,map_zero,
    zero_add]
  rw [hw.isSymmSndFDerivAt (by simp) w v,hw.isSymmSndFDerivAt (by simp) w (J n v)]


/-- For a field with divergence-free rotation JW, the covector in the
scalar-curvature variation is the divergence of its antiholomorphic derivative. -/
theorem anti_divergence (ha : ContDiffAt ℝ ∞ (logDens A) x)
    (hw : ContDiffAt ℝ ∞ W x)
    (hzero : ∀ᶠ y in 𝓝 x, wdiv A (fun z => J n (W z)) y = 0) (v : Coord n) :
    wdiv A (fun z => antiPart (fderiv ℝ W z) v) x =
    variationCovector A W x (J n v) := by
  have hz : wdiv A (fun z => J n (W z)) =ᶠ[𝓝 x] fun _ => 0 := hzero
  have h := wdivD ha hw (J n) (J n v)
  rw [hz.fderiv_eq, fderiv_const_apply,zero_apply] at h
  have h' := wdivD ha hw (ContinuousLinearMap.id ℝ (Coord n)) v
  simp only [ContinuousLinearMap.id_apply,ContinuousLinearMap.id_comp] at h'
  rw [wdiv,antiD hw]
  change trCLM n _ + _ = _
  rw [map_smul,map_add,smul_eq_mul,trCLM_apply,trCLM_apply,
    variationCovector,sub_apply,dc_apply,curv_apply,antiPart_apply]
  change _ = -fderiv ℝ (wdiv A W) x (J n (J n v)) / 2 -
    (fderiv ℝ (fderiv ℝ (logDens A)) x (J n v) (J n (W x)) -
      fderiv ℝ (fderiv ℝ (logDens A)) x (W x) (J n (J n v))) / 2
  rw [J_sq,map_neg,h',map_neg,map_smul,smul_eq_mul,map_add,
    ha.isSymmSndFDerivAt (by simp) (W x) v]
  linarith only [h]

theorem div_rotation_gradient {om : Forms n Y} (ho : Kahler om) (c : Patch n Y)
    {x : Coord n} (hx : x ∈ c.dom) {u : Coord n → ℝ}
    (hw : ContDiffOn ℝ ∞ W c.dom) (hu : ContDiffOn ℝ ∞ u c.dom)
    (hg : ∀ y ∈ c.dom, ∀ v, om c y (W y) (J n v) = fderiv ℝ u y v) :
    wdiv (om c) (fun z => J n (W z)) x = 0 := by
  have hW : ContDiffAt ℝ ∞ (fun z => J n (W z)) x := (J n).contDiff.contDiffAt.comp x (hw.contDiffAt (c.openDom.mem_nhds hx))
  have hU := hu.contDiffAt (c.openDom.mem_nhds hx)
  have h : (fun z => om c z (J n (W z))) =ᶠ[𝓝 x] fun z => -fderiv ℝ u z := by
    filter_upwards [c.openDom.mem_nhds hx] with z hz
    apply ContinuousLinearMap.ext
    intro v
    have he : om c z (J n (W z)) (J n (J n v)) = om c z (W z) (J n v) :=
      ((ho.1 c).2.2 z hz).2.1 _ _
    rw [J_sq,map_neg,hg z hz] at he
    exact neg_eq_iff_eq_neg.mp he
  rw [wdiv_trace ho c hx hW,traceA]
  apply Finset.sum_eq_zero
  intro ij _
  rw [localExterior,altJet_apply,h.fderiv_eq,fderiv_fun_neg,
    neg_apply,neg_apply,neg_apply,neg_apply,hU.isSymmSndFDerivAt (by simp) _ _,sub_self,mul_zero]


theorem wdiv_anti_apply (ha : ContDiffAt ℝ ∞ (logDens A) x)
    (hw : ContDiffAt ℝ ∞ W x)
    (hzero : ∀ᶠ y in 𝓝 x, wdiv A (fun z => J n (W z)) y = 0) :
    wdiv A (fun z => antiPart (fderiv ℝ W z) (W z)) x =
      variationCovector A W x (J n (W x)) +
      rTrace ((antiPart (fderiv ℝ W x)).comp (fderiv ℝ W x)) := by
  have hac := ((anti_smooth hw).differentiableAt (by simp)).hasFDerivAt
  have ha₁ := hac.clm_apply (hw.differentiableAt (by simp)).hasFDerivAt
  have ha₂ := hac.clm_apply (hasFDerivAt_const (W x) x (𝕜 := ℝ))
  rw [← anti_divergence ha hw hzero]
  unfold wdiv
  rw [ha₁.fderiv,ha₂.fderiv,ContinuousLinearMap.comp_zero,zero_add]
  change trCLM n (_ + _) + _ = _
  rw [map_add,trCLM_apply,trCLM_apply]
  ring

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
