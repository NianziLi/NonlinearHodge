import NonlinearBKNMorphism.Geometry.HarmonicMetric.FlatFubiniStudy

/-!
# The flat product metric is compatible with both affine charts

The first coordinate changes by a translation. In the other coordinate
one may multiply by a unit complex number, with or without inversion.
-/

noncomputable section
open Set Filter Topology Complex
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace NonlinearBKNMorphism.Polarized.Jumping.FlatFS

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 256

def changeChart (i j : Bool) (d k : ℂ) (x : Z) : Z :=
  ![x 0 + d,k * (if i=j then x 1 else (x 1)⁻¹)]

theorem holomorphic (i j : Bool) (d k : ℂ) (x : Z) (hx : i ≠ j → x 1 ≠ 0) :
    DifferentiableAt ℂ (changeChart i j d k) x := by
  apply differentiableAt_pi.mpr
  intro l
  fin_cases l
  · exact (differentiableAt_apply (0 : Fin 2) x).add_const d
  · change DifferentiableAt ℂ (fun z : Z => k * (if i=j then z 1 else (z 1)⁻¹)) x
    by_cases he : i = j
    · simp only [he,↓reduceIte]
      exact (differentiableAt_apply (1 : Fin 2) x).const_mul k
    · simp only [he,↓reduceIte]
      have hv : DifferentiableAt ℂ (fun z : Z => z 1) x := differentiableAt_apply _ _
      exact (hv.inv (hx he)).const_mul k

def factor (i j : Bool) (k w : ℂ) := if i = j then k else -k / w ^ 2

theorem derivative (i j : Bool) (d k : ℂ) (x : Z) (hx : i ≠ j → x 1 ≠ 0) (v : Z) :
    fderiv ℝ (changeChart i j d k) x v = ![v 0,factor i j k (x 1) * v 1] := by
  have h := along ((holomorphic i j d k x hx).restrictScalars ℝ) v
  have hv : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  funext l
  fin_cases l
  · exact (hasDerivAt_pi.mp h 0).unique ((hasDerivAt_pi.mp hv 0).add_const d)
  · have h₁ := hasDerivAt_pi.mp h 1
    change HasDerivAt (fun s : ℝ => k * (if i=j then (x + s • v) 1 else ((x+s • v) 1)⁻¹)) _ 0 at h₁
    change fderiv ℝ (changeChart i j d k) x v 1 = factor i j k (x 1) * v 1
    by_cases he : i = j
    · simp only [factor,he,↓reduceIte] at h₁ ⊢
      exact h₁.unique ((hasDerivAt_pi.mp hv 1).const_mul k)
    · simp only [factor,he,↓reduceIte] at h₁ ⊢
      rw [h₁.unique (((hasDerivAt_pi.mp hv 1).inv (by simpa using hx he)).const_mul k)]
      simp
      ring

theorem denom_eq (x : Z) : denom x = 1 + ‖x 1‖ ^ 2 := by
  rw [denom,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem area_mul (v w : Z) (k : ℂ) :
    area 1 ![v 0,k*v 1] ![w 0,k*w 1] = ‖k‖ ^ 2 * area 1 v w := by
  simp [area_apply,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem factor_formula (i j : Bool) (d k : ℂ) (hk : ‖k‖ = 1) (x : Z)
    (hx : i ≠ j → x 1 ≠ 0) :
    denom (changeChart i j d k x) = denom x * ‖factor i j k (x 1)‖ := by
  rw [denom_eq,denom_eq]
  by_cases he : i = j
  · simp [changeChart,factor,he,hk]
  · have hn := norm_ne_zero_iff.mpr (hx he)
    simp [changeChart,factor,he,hk]
    field_simp
    ring

theorem overlap (a b : ℝ) (i j : Bool) (d k : ℂ) (hk : ‖k‖ = 1) (x : Z)
    (hx : i ≠ j → x 1 ≠ 0) (v w : Z) :
    metric a b x v w = metric a b (changeChart i j d k x)
      (fderiv ℝ (changeChart i j d k) x v) (fderiv ℝ (changeChart i j d k) x w) := by
  have h : ‖factor i j k (x 1)‖ ≠ 0 := by
    have hp := (pos (changeChart i j d k x)).ne'
    rw [factor_formula i j d k hk x hx] at hp
    exact fun e => hp (by rw [e,mul_zero])
  rw [metric_apply,metric_apply,derivative i j d k x hx,derivative i j d k x hx,
    area_mul,factor_formula i j d k hk x hx]
  change _ = a * area 0 v w + _
  have hd := (pos x).ne'
  field_simp

end NonlinearBKNMorphism.Polarized.Jumping.FlatFS

