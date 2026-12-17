import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinJointHolomorphicity

/-! # Cancellation of the varying type in the joint exterior bracket -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.HitchinSlice

open Filter
open scoped ContDiff Topology

/-- The real-linear conjugation on the tangent of a curve chart. -/
abbrev curveConjugation : ℂ →L[ℝ] ℂ :=
  Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap

/-- The operator N in the Beltrami chart, with N(w) = ν conjugate(w).
The parameter ν includes the factor in the chart shift 1 + Jm/2. -/
def beltramiAntilinear (ν : ℂ) : ℂ →L[ℝ] ℂ := ν • curveConjugation

/-- The scalar parameter ν prescribes the shift in the CTW chart
with its normalization Jm/2. -/
theorem beltramiShift_curve (ν : ℂ) :
    beltramiShift (Complex.I • ContinuousLinearMap.id ℝ ℂ)
      (-(2 * Complex.I) • beltramiAntilinear ν) = beltramiAntilinear ν := by
  apply ContinuousLinearMap.ext
  intro w
  change (1 / 2 : ℝ) • (Complex.I * (-(2 * Complex.I) * (ν * star w))) = ν * star w
  rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  calc
    _ = -(Complex.I * Complex.I) * (ν * star w) := by ring
    _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul]

/-- The determinant of the real endomorphism 1 ± N. -/
def beltramiDet (ν : ℂ) : ℂ := 1 - ν * star ν

theorem star_beltramiDet (ν : ℂ) : star (beltramiDet ν) = beltramiDet ν := by
  change (starRingEnd ℂ) (1 - ν * star ν) = _
  simp [beltramiDet, mul_comm]

/-- The chart denominator is nonzero on the usual Beltrami domain. -/
theorem beltramiDet_ne_zero_of_norm_lt_one (ν : ℂ) (small : ‖ν‖ < 1) : beltramiDet ν ≠ 0 := by
  have h : Complex.normSq ν < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg ν, mul_pos (sub_pos.mpr small) (by positivity : 0 < 1 + ‖ν‖)]
  unfold beltramiDet
  rw [show ν * star ν = (Complex.normSq ν : ℂ) from Complex.mul_conj ν,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ne_eq, Complex.ofReal_eq_zero]
  exact (sub_pos.mpr h).ne'

/-- A uniform Sobolev-to-pointwise bound puts every chart parameter
in the nonsingular Beltrami domain near the origin. -/
theorem eventually_beltramiDet_ne_zero_of_bound
    {P X : Type*} [NormedAddCommGroup P] (ν : P → X → ℂ) (c : ℝ)
    (bound : ∀ p x, ‖ν p x‖ ≤ c * ‖p‖) :
    ∀ᶠ p in 𝓝 (0 : P), ∀ x, beltramiDet (ν p x) ≠ 0 := by
  have cont : ContinuousAt (fun p : P => c * ‖p‖) 0 :=
    (continuous_const.mul continuous_norm).continuousAt
  have near : ∀ᶠ p in 𝓝 (0 : P), c * ‖p‖ < 1 :=
    cont.eventually (gt_mem_nhds (by simp : c * ‖(0 : P)‖ < 1))
  exact near.mono fun p hp x => beltramiDet_ne_zero_of_norm_lt_one _ ((bound p x).trans_lt hp)

/-- On the real tangent plane of a complex curve the inverse is
(1 − N)/det(1 + N). -/
theorem beltramiAntilinear_inverse (ν : ℂ) (unit : beltramiDet ν ≠ 0) :
    Ring.inverse (1 + beltramiAntilinear ν) =
      (beltramiDet ν)⁻¹ • (1 - beltramiAntilinear ν) := by
  let r := (beltramiDet ν)⁻¹ • (1 - beltramiAntilinear ν)
  have starInv : star (beltramiDet ν)⁻¹ = (beltramiDet ν)⁻¹ := by
    change (starRingEnd ℂ) ((beltramiDet ν)⁻¹) = _
    rw [map_inv₀, show (starRingEnd ℂ) (beltramiDet ν) = _ from star_beltramiDet ν]
  have lr : (1 + beltramiAntilinear ν) * r = 1 := by
    apply ContinuousLinearMap.ext
    intro w
    change (beltramiDet ν)⁻¹ * (w - ν * star w) +
      ν * star ((beltramiDet ν)⁻¹ * (w - ν * star w)) = w
    change (beltramiDet ν)⁻¹ * (w - ν * star w) +
      ν * (starRingEnd ℂ) ((beltramiDet ν)⁻¹ * (w - ν * star w)) = w
    rw [map_mul, show (starRingEnd ℂ) ((beltramiDet ν)⁻¹) = _ from starInv, map_sub, map_mul]
    simp only [starRingEnd_apply, star_star]
    calc
      _ = (beltramiDet ν)⁻¹ * (beltramiDet ν * w) := by unfold beltramiDet; ring
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ unit, one_mul]
  have rl : r * (1 + beltramiAntilinear ν) = 1 := by
    apply ContinuousLinearMap.ext
    intro w
    change (beltramiDet ν)⁻¹ * (w + ν * star w - ν * star (w + ν * star w)) = w
    calc
      _ = (beltramiDet ν)⁻¹ * (beltramiDet ν * w) := by
        simp only [star_add, star_mul, star_star, beltramiDet]
        ring
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ unit, one_mul]
  let g : (ℂ →L[ℝ] ℂ)ˣ := ⟨1 + beltramiAntilinear ν, r, lr, rl⟩
  exact Ring.inverse_unit g

section Coefficients

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A]
  [IsScalarTower ℝ ℂ A]

/-- The reference (1,0) coefficient and its evaluation on the real
tangent plane. -/
def curveHiggsForm (h : A) : ℂ →L[ℝ] A :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight h).restrictScalars ℝ

/-- A reference (0,1) coefficient. -/
def curveConnectionForm (b : A) : ℂ →L[ℝ] A := (curveHiggsForm b).comp curveConjugation

def curveHiggsInChart (ν : ℂ) (h : A) : ℂ →L[ℝ] A :=
  (curveHiggsForm h).comp (1 - beltramiAntilinear ν)

def curveConnectionInChart (ν : ℂ) (b : A) : ℂ →L[ℝ] A :=
  (curveConnectionForm b).comp (Ring.inverse (1 + beltramiAntilinear ν))

@[simp] theorem curveHiggsInChart_apply (ν : ℂ) (h : A) (w : ℂ) :
    curveHiggsInChart ν h w = (w - ν * star w) • h :=
  rfl

theorem curveConnectionInChart_apply (ν : ℂ) (unit : beltramiDet ν ≠ 0) (b : A) (w : ℂ) :
    curveConnectionInChart ν b w =
      ((beltramiDet ν)⁻¹ * (star w - star ν * w)) • b := by
  rw [curveConnectionInChart, beltramiAntilinear_inverse ν unit]
  change star ((beltramiDet ν)⁻¹ * (w - ν * star w)) • b = _
  congr 1
  simp only [star_mul, star_sub, star_star, star_inv₀, star_beltramiDet]
  ring

/-- Evaluate the exterior bracket of two one-forms on a pair of real
tangent vectors. -/
def exteriorBracketAt (bracket : A →ₗ[ℂ] A →ₗ[ℂ] A) (a h : ℂ →L[ℝ] A) (u v : ℂ) : A :=
  bracket (a u) (h v) - bracket (a v) (h u)

/-- The inverse in the varying connection coefficient cancels the
determinant from the exterior product with the Higgs coefficient. -/
theorem exteriorBracketAt_curveChart (bracket : A →ₗ[ℂ] A →ₗ[ℂ] A)
    (ν : ℂ) (unit : beltramiDet ν ≠ 0) (b h : A) (u v : ℂ) :
    exteriorBracketAt bracket (curveConnectionInChart ν b) (curveHiggsInChart ν h) u v =
      exteriorBracketAt bracket (curveConnectionForm b) (curveHiggsForm h) u v := by
  unfold exteriorBracketAt
  simp only [curveConnectionInChart_apply ν unit, curveHiggsInChart_apply, map_smul, LinearMap.smul_apply,
    smul_smul]
  change _ = bracket (star u • b) (v • h) - bracket (star v • b) (u • h)
  simp only [map_smul, LinearMap.smul_apply, smul_smul, ← sub_smul]
  congr 1
  calc
    _ = (beltramiDet ν)⁻¹ * (beltramiDet ν * (star u * v - star v * u)) := by
      unfold beltramiDet
      ring
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ unit, one_mul]; ring

/-- Adjoining the connection coefficient makes it of the same type
as the Higgs coefficient, so its entire exterior bracket vanishes. -/
theorem exteriorBracketAt_adjoint_curveChart_eq_zero (bracket : A →ₗ[ℂ] A →ₗ[ℂ] A)
    (adjoint : A →L[ℝ] A)
    (anti : ∀ (z : ℂ) (a : A), adjoint (z • a) = star z • adjoint a)
    (ν : ℂ) (unit : beltramiDet ν ≠ 0) (b h : A) (u v : ℂ) :
    exteriorBracketAt bracket (adjoint.comp (curveConnectionInChart ν b)) (curveHiggsInChart ν h) u v = 0 := by
  simp only [exteriorBracketAt, ContinuousLinearMap.comp_apply, curveConnectionInChart_apply ν unit,
    curveHiggsInChart_apply, anti, map_smul, LinearMap.smul_apply, smul_smul,
    star_mul, star_sub, star_star, star_inv₀, star_beltramiDet, ← sub_smul]
  have hsc : (v - ν * star v) * ((u - star u * ν) * (beltramiDet ν)⁻¹) -
      (u - ν * star u) * ((v - star v * ν) * (beltramiDet ν)⁻¹) = 0 := by ring
  rw [hsc, zero_smul]

/-- The joint residual bracket in the canonical curve chart depends
only on the reference coefficients, with the normalization of the
Chern–Singer connection. -/
theorem exteriorBracketAt_chernSinger_curveChart
    (bracket : A →ₗ[ℂ] A →ₗ[ℂ] A) (adjoint : A →L[ℝ] A)
    (anti : ∀ (z : ℂ) (a : A), adjoint (z • a) = star z • adjoint a)
    (ν : ℂ) (unit : beltramiDet ν ≠ 0) (b h : A) (u v : ℂ) :
    exteriorBracketAt bracket (chernSingerOffset adjoint (curveConnectionInChart ν b))
        (curveHiggsInChart ν h) u v =
      (1 / (2 * Complex.I)) • exteriorBracketAt bracket (curveConnectionForm b) (curveHiggsForm h) u v := by
  have hAdj := exteriorBracketAt_adjoint_curveChart_eq_zero bracket adjoint anti ν unit b h u v
  have hChart := exteriorBracketAt_curveChart bracket ν unit b h u v
  simp only [exteriorBracketAt, chernSingerOffset_apply, ContinuousLinearMap.smul_apply, map_smul,
    LinearMap.smul_apply, ContinuousLinearMap.add_apply, map_add, ← smul_sub]
  apply congrArg ((1 / (2 * Complex.I)) • ·)
  calc
    _ = exteriorBracketAt bracket (curveConnectionInChart ν b) (curveHiggsInChart ν h) u v +
        exteriorBracketAt bracket (adjoint.comp (curveConnectionInChart ν b)) (curveHiggsInChart ν h) u v := by
      simp only [exteriorBracketAt, ContinuousLinearMap.add_apply, LinearMap.add_apply]
      abel
    _ = _ := by rw [hChart, hAdj, add_zero]; rfl

end Coefficients

end NonlinearHodge.PaperGeometry.HitchinSlice
