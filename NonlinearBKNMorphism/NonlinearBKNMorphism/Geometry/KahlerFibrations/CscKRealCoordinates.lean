import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.ChernMetricWithUnitaryLifts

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

abbrev EndR (n : ℕ) := Coord n →L[ℝ] Coord n

def J (n : ℕ) : EndR n :=
  Complex.I • ContinuousLinearMap.id ℝ (Coord n)

theorem J_apply (v : Coord n) : J n v = Complex.I • v := rfl

theorem J_sq (v : Coord n) : J n (J n v) = -v := by
  rw [J_apply,J_apply,smul_smul,Complex.I_mul_I,neg_smul,one_smul]

def antiPart (B : EndR n) : EndR n :=
  (2:ℝ)⁻¹ • (B + ((J n).comp B).comp (J n))

theorem antiPart_apply (B : EndR n) (v : Coord n) :
    antiPart B v = (2:ℝ)⁻¹ • (B v + J n (B (J n v))) := rfl

def rTrace (B : EndR n) : ℝ :=
  ∑ i : Fin n × Bool, (realFrame n).coord i (B (realFrame n i))

def logDens (A : Coord n → Bilinear n) (z : Coord n) : ℝ :=
  Real.log (symplecticDensity (A z))

def wdiv (A : Coord n → Bilinear n) (W : Coord n → Coord n) (x : Coord n) : ℝ :=
  rTrace (fderiv ℝ W x) + fderiv ℝ (logDens A) x (W x)

def dc (f : Coord n → ℝ) (x : Coord n) : Covector n :=
  -(2:ℝ)⁻¹ • ((fderiv ℝ f x).comp (J n))

theorem dc_apply (f : Coord n → ℝ) (x v : Coord n) :
    dc f x v = -(fderiv ℝ f x (Complex.I • v))/2 := by
  simp only [dc,smul_apply,ContinuousLinearMap.comp_apply,J_apply,
    smul_eq_mul]
  ring

/-- The local complex Hessian i∂∂̄ f, in real tangent coordinates. -/
def curv (f : Coord n → ℝ) (x : Coord n) : Bilinear n :=
  (2:ℝ)⁻¹ • (((fderiv ℝ (fderiv ℝ f) x).flip.comp (J n)) -
    (((fderiv ℝ (fderiv ℝ f) x).flip.comp (J n)).flip))

theorem curv_apply (f : Coord n → ℝ) (x v w : Coord n) :
    curv f x v w = (fderiv ℝ (fderiv ℝ f) x w (Complex.I • v) -
      fderiv ℝ (fderiv ℝ f) x v (Complex.I • w))/2 := by
  simp only [curv,smul_apply,ContinuousLinearMap.comp_apply,
    sub_apply,ContinuousLinearMap.flip_apply,J_apply,smul_eq_mul]
  ring

def traceA (A T : Bilinear n) : ℝ :=
  ∑ ij : Idx n × Idx n, contractionCoeff A ij * T (realFrame n ij.2) (realFrame n ij.1)

/-- Scalar curvature in the normalization Λ_ω Ric(ω). The logarithm of
the real volume density agrees with log det(g_{j k̄}) up to a constant. -/
def scalar (A : Coord n → Bilinear n) (x : Coord n) : ℝ :=
  - traceA (A x) (curv (logDens A) x)

def variationCovector (A : Coord n → Bilinear n) (W : Coord n → Coord n)
    (x : Coord n) : Covector n :=
  dc (wdiv A W) x - curv (logDens A) x (W x)

theorem dc_exterior {f : Coord n → ℝ} {x : Coord n} (h : ContDiffAt ℝ ∞ f x) :
    localExterior (dc f) x = curv f x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := h.fderiv_right (by simp)
  have hb : ContDiffAt ℝ ∞ (dc f) x :=
    (contDiffAt_const (c := -(2:ℝ)⁻¹)).smul (hd.clm_comp (contDiffAt_const (c := J n)))
  have he (v w : Coord n) :
      fderiv ℝ (dc f) x v w = fderiv ℝ (fun z => ChernCircle.connection f z w 0) x v := by
    have hdc : (fun z => ChernCircle.connection f z w 0) = fun z => dc f z w := by
      ext z
      rw [ChernCircle.connection,dc_apply,zero_sub,neg_div]
    have hh := (hb.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const w x (𝕜 := ℝ))
    rw [hdc,hh.fderiv]
    simp
  ext v w
  rw [localExterior,altJet_apply,he,he,ChernCircle.connection_curvature h,curv_apply]
  rfl

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
