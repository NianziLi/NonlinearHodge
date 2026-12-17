import ComplexFiberBundle.Geometry.KahlerFibrations.ExactRealPotential
import ComplexFiberBundle.Geometry.PeriodMaps.RelativeHodgeKernel

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
namespace RealPeriod

variable {n : ℕ}

open Complex

def J : Coord n →L[ℝ] Coord n := I • ContinuousLinearMap.id ℝ (Coord n)

/-- Twice the real part of ∂̄v, equivalently d Re v + 2 dᶜ Im v. -/
def realBar (v : Coord n → ℂ) (z : Coord n) : Covector n :=
  fderiv ℝ (re ∘ v) z - (fderiv ℝ (im ∘ v) z).comp J

variable {v w : Coord n → ℂ} {z : Coord n}

theorem realBar_apply (hv : DifferentiableAt ℝ v z) (a : Coord n) :
    realBar v z a = (fderiv ℝ v z a).re - (fderiv ℝ v z (I • a)).im := by
  have hr := (reCLM.hasFDerivAt.comp z hv.hasFDerivAt).fderiv
  have hi := (imCLM.hasFDerivAt.comp z hv.hasFDerivAt).fderiv
  unfold realBar
  change fderiv ℝ (reCLM ∘ v) z a - fderiv ℝ (imCLM ∘ v) z (I • a) = _
  rw [hr,hi]
  rfl

theorem realBar_smooth (hv : ContDiffAt ℝ ∞ v z) : ContDiffAt ℝ ∞ (realBar v) z := by
  have hr : ContDiffAt ℝ ∞ (re ∘ v) z := reCLM.contDiff.contDiffAt.comp z hv
  have hi : ContDiffAt ℝ ∞ (im ∘ v) z := imCLM.contDiff.contDiffAt.comp z hv
  exact (hr.fderiv_right (by simp)).sub
    ((hi.fderiv_right (by simp)).clm_comp contDiffAt_const)

theorem realBar_sub (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z) :
    realBar (v - w) z = realBar v z - realBar w z := by
  ext t
  rw [realBar_apply (hv.sub hw),sub_apply,realBar_apply hv,realBar_apply hw,
    fderiv_sub hv hw]
  simp only [sub_apply,sub_re,sub_im]
  ring

theorem realBar_zero (hv : DifferentiableAt ℂ v z) : realBar v z = 0 := by
  ext a
  rw [realBar_apply (hv.restrictScalars ℝ),
    (hv.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [map_smul,smul_eq_mul]

theorem hol_of_zero (hv : DifferentiableAt ℝ v z) (hz : realBar v z = 0) :
    DifferentiableAt ℂ v z := by
  let r := fderiv ℝ v z
  have h (a : Coord n) : (r (I • a)).im = (r a).re :=
    (sub_eq_zero.mp ((realBar_apply hv a).symm.trans (DFunLike.congr_fun hz a))).symm
  have hI (a : Coord n) : r (I • a) = I • r a := by
    have h' := h (I • a)
    rw [smul_smul,I_mul_I,neg_smul,one_smul,map_neg,neg_im] at h'
    apply Complex.ext
    · rw [h'.symm,smul_eq_mul,I_mul_re]
    · rw [h,smul_eq_mul,I_mul_im]
  let L : Coord n →L[ℂ] ℂ :=
    { toFun := r
      map_add' := map_add r
      map_smul' := by
        intro c a
        change r (c • a) = c • r a
        rw [← re_add_im c,add_smul,add_smul,mul_smul,mul_smul,map_add]
        simp only [Complex.coe_smul, hI, map_smul]
      cont := r.continuous }
  refine ⟨L,?_⟩
  rw [hasFDerivAt_iff_isLittleO]
  have hh := hasFDerivAt_iff_isLittleO.mp hv.hasFDerivAt
  exact hh

theorem realBar_transport {k : Coord n → Coord n} (hk : DifferentiableAt ℂ k z)
    (hv : DifferentiableAt ℝ v (k z)) (a : Coord n) :
    realBar (v ∘ k) z a = realBar v (k z) (fderiv ℝ k z a) := by
  rw [realBar_apply (hv.comp z (hk.restrictScalars ℝ)),realBar_apply hv,
    fderiv_comp z hv (hk.restrictScalars ℝ),(hk.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_restrictScalars',map_smul]

theorem realBar_eval_jet {u : Coord n → ℝ} (hu : ContDiffAt ℝ ∞ u z)
    (a b : Coord n) :
    fderiv ℝ (fun t => (fderiv ℝ u t).comp J) z a b =
      fderiv ℝ (fderiv ℝ u) z a (I • b) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  let L : Covector n →L[ℝ] Covector n := (ContinuousLinearMap.compL ℝ _ _ ℝ).flip J
  exact DFunLike.congr_fun (DFunLike.congr_fun (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv a) b

theorem realBar_exterior (hv : ContDiffAt ℝ ∞ v z) (a b : Coord n) :
    localExterior (realBar v) z a b =
      fderiv ℝ (fderiv ℝ (im ∘ v)) z b (I • a) -
      fderiv ℝ (fderiv ℝ (im ∘ v)) z a (I • b) := by
  have hr : ContDiffAt ℝ ∞ (re ∘ v) z := reCLM.contDiff.contDiffAt.comp z hv
  have hi : ContDiffAt ℝ ∞ (im ∘ v) z := imCLM.contDiff.contDiffAt.comp z hv
  have hr' := (hr.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hi' : DifferentiableAt ℝ (fun t => (fderiv ℝ (im ∘ v) t).comp J) z :=
    ((hi.fderiv_right (m := ∞) (by simp)).clm_comp
      (contDiffAt_const (c := (J : Coord n →L[ℝ] Coord n)))).differentiableAt (by simp)
  have h := hr.isSymmSndFDerivAt (by simp) a b
  rw [localExterior,altJet_apply]
  change fderiv ℝ (fderiv ℝ (re ∘ v) - fun t => (fderiv ℝ (im ∘ v) t).comp J) z a b -
    fderiv ℝ (fderiv ℝ (re ∘ v) - fun t => (fderiv ℝ (im ∘ v) t).comp J) z b a = _
  rw [fderiv_sub hr' hi']
  simp only [sub_apply,realBar_eval_jet hi,h]
  ring

theorem realBar_11 (hv : ContDiffAt ℝ ∞ v z) (a b : Coord n) :
    localExterior (realBar v) z (I • a) (I • b) = localExterior (realBar v) z a b := by
  have hi : ContDiffAt ℝ ∞ (im ∘ v) z := imCLM.contDiff.contDiffAt.comp z hv
  have h := hi.isSymmSndFDerivAt (by simp)
  rw [realBar_exterior hv,realBar_exterior hv,smul_smul,smul_smul,I_mul_I,neg_smul,
    neg_smul,one_smul,one_smul,map_neg,map_neg,h (I • a) b,h (I • b) a]
  ring

def liftI {X : Type} (u : X → ℝ) (x : X) : ℂ := ((1/2 : ℝ) * u x : ℝ) * I

theorem liftI_smooth {u : Coord n → ℝ} (hu : ContDiffAt ℝ ∞ u z) :
    ContDiffAt ℝ ∞ (liftI u) z :=
  (ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_const.mul hu)).mul contDiffAt_const

theorem realBar_liftI {u : Coord n → ℝ} (hu : ContDiffAt ℝ ∞ u z) (a b : Coord n) :
    localExterior (realBar (liftI u)) z a b =
      (fderiv ℝ (fderiv ℝ u) z b (I • a) -
        fderiv ℝ (fderiv ℝ u) z a (I • b)) / 2 := by
  rw [realBar_exterior (liftI_smooth hu)]
  have h : im ∘ liftI u = (1/2 : ℝ) • u := by
    funext t
    simp [liftI]
  rw [h]
  have hh : fderiv ℝ ((1/2 : ℝ) • u) =ᶠ[𝓝 z] (1/2 : ℝ) • fderiv ℝ u := by
    have hu' : ContDiffAt ℝ 1 u z := hu.of_le (by simp)
    filter_upwards [hu'.eventually (by simp)] with t ht
    exact fderiv_const_smul (ht.differentiableAt (by simp)) _
  rw [hh.fderiv_eq,fderiv_const_smul ((hu.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp))]
  simp only [smul_apply,smul_eq_mul]
  ring

theorem realBar_real {u : Coord n → ℝ} :
    realBar (fun y => (u y : ℂ)) z = fderiv ℝ u z := by
  have hr : re ∘ (fun y => (u y : ℂ)) = u := by funext t; simp
  have hi : im ∘ (fun y => (u y : ℂ)) = (fun _ => (0:ℝ)) := by funext t; simp
  simp [realBar,hr,hi]

theorem corrected {u b : Coord n → ℝ} (hv : ContDiffAt ℝ ∞ v z) (hu : ContDiffAt ℝ ∞ u z)
    (hb : ContDiffAt ℝ ∞ b z)
    (he : fderiv ℝ b z = realBar v z - realBar (liftI u) z) :
    DifferentiableAt ℂ (v - liftI u - fun t => (b t : ℂ)) z := by
  have h : DifferentiableAt ℝ (v - liftI u) z := (hv.sub (liftI_smooth hu)).differentiableAt (by simp)
  have h' : DifferentiableAt ℝ (fun t => (b t : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z (hb.differentiableAt (by simp))
  apply hol_of_zero (h.sub h')
  rw [realBar_sub h h',realBar_sub (hv.differentiableAt (by simp))
    ((liftI_smooth hu).differentiableAt (by simp)),realBar_real,he,sub_self]

end RealPeriod
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
