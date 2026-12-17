import Mathlib
import ComplexFiberBundle.Geometry.Mabuchi.RoofGram
import ComplexFiberBundle.Geometry.Mabuchi.PotentialVolume
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set MeasureTheory Bornology
open scoped Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.Mabuchi
open IntegralTransport PotentialEstimate WeakGeodesic

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}


def formGaussian (A : Bilinear n) (w : Coord n) : ℝ :=
  Real.exp (-(A w (Complex.I • w)) / 2)

theorem formGaussian_continuous (A : Bilinear n) : Continuous (formGaussian A) := by
  unfold formGaussian
  fun_prop

def modelGaussian (n : ℕ) (w : Coord n) : ℝ :=
  ∏ i, Real.exp (-((w i).re ^ 2 + (w i).im ^ 2) / 2)

private theorem plane_gaussian_pos :
    0 < ∫ z : ℂ, Real.exp (-(z.re ^ 2 + z.im ^ 2) / 2) := by
  let f := fun x : ℝ => Real.exp (-(1/2 : ℝ) * x ^ 2)
  let g := fun z : ℝ × ℝ => f z.1 * f z.2
  have he (z : ℂ) : Real.exp (-(z.re ^ 2 + z.im ^ 2) / 2) =
      g (Complex.measurableEquivRealProd z) := by
    change _ = f z.re * f z.im
    unfold f
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [Complex.volume_preserving_equiv_real_prod.integral_comp' g]
  change 0 < ∫ z : ℝ × ℝ, f z.1 * f z.2 ∂(volume.prod volume)
  rw [integral_prod_mul]
  unfold f
  rw [integral_gaussian]
  positivity

theorem modelGaussian_pos (n : ℕ) : 0 < ∫ w, modelGaussian n w := by
  unfold modelGaussian
  exact (integral_fintype_prod_volume_eq_pow (ι := Fin n)
    (fun z : ℂ => Real.exp (-(z.re ^ 2 + z.im ^ 2) / 2))).symm ▸
      pow_pos plane_gaussian_pos (Fintype.card (Fin n))

theorem gaussian_transport (P : Coord n →L[ℝ] Coord n) (hp : P.det ≠ 0)
    (f : Coord n → ℝ) :
    (∫ w, f w) = |P.det| * ∫ w, f (P w) := by
  let e := P.toLinearMap.equivOfDetNeZero hp
  have hi : Set.InjOn P univ := e.injective.injOn
  have hs : P '' univ = univ := by
    rw [image_univ]
    exact Set.range_eq_univ.mpr e.surjective
  have he := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Coord n))
    (f := P) (f' := fun _ => P) MeasurableSet.univ
    (fun _ _ => P.hasFDerivAt.hasFDerivWithinAt) hi f
  rwa [hs,setIntegral_univ,setIntegral_univ,integral_smul,smul_eq_mul] at he

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
