import ComplexFiberBundle.Geometry.PeriodMaps.PeriodPullback

/-! # Gauss–Manin and the conjugate Higgs field after pullback -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "L" => W →L[ℝ] W

set_option maxHeartbeats 600000 in
/-- The actual real derivative of the horizontal coordinates of a pulled
back family with fixed logarithmic periods. -/
theorem horizontal_along_periodMap (π : E → L × L) (b u : E)
    (dπ : E →L[ℝ] L × L) (hπ : HasFDerivAt π dπ b)
    (y : Lˣ) (hy : (π b).2 = y) (z : Coordinates W) :
    deriv (fun r : ℝ => horizontalCoordinates (π (b + r • u)).1 (π (b + r • u)).2 z) 0 =
      (((dπ u).1 z.1.1,(dπ u).2 z.1.1),
       (0,(↑y⁻¹ : L) (-((dπ u).1 z.1.2) -
         (dπ u).2 (horizontalCoordinates (π b).1 (π b).2 z).2.2))) := by
  have h := hπ
  rw [show b = b + (0 : ℝ) • u by simp] at h
  have line : HasDerivAt (fun r : ℝ => b + r • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add b
  have v : HasDerivAt (fun r : ℝ => π (b + r • u)) (dπ u) 0 := h.comp_hasDerivAt 0 line
  have hw := hasDerivAt_horizontalCoordinates v.fst v.snd y (by simpa only [zero_smul, add_zero] using hy) z
  simpa only [zero_smul, add_zero] using! hw.deriv

/-- The conjugate Higgs field equals the anti-Dolbeault component of
the Gauss–Manin correction for the pulled-back family.  Both sides are
computed from its actual horizontal derivatives in directions u and i u. -/
theorem conjugateHiggs_along_periodMap (π : E → L × L) (b u : E)
    (dπ : E →L[ℝ] L × L) (hπ : HasFDerivAt π dπ b)
    (hCR : dπ (Complex.I • u) = (-(dπ u).2,(dπ u).1))
    (y : Lˣ) (hy : (π b).2 = y) (z : Coordinates W) (l : W →ₗ[ℝ] ℝ) :
    let H := fun v : E => deriv (fun r : ℝ =>
      horizontalCoordinates (π (b + r • v)).1 (π (b + r • v)).2 z) 0
    let p := (horizontalCoordinates (π b).1 (π b).2 z).2
    let θ := pulledHiggs (dπ u).1 (dπ u).2 p
    holVariation (star (component l (H u).1)) (star (component l (H (Complex.I • u)).1)) = 0 ∧
    component l (structureB (structureA (ContinuousLinearEquiv.ofUnit y).toLinearEquiv θ)).2 =
      star (holVariation (star (component l (H u).2)) (star (component l (H (Complex.I • u)).2))) := by
  dsimp only
  rw [horizontal_along_periodMap π b u dπ hπ y hy, horizontal_along_periodMap π b (Complex.I • u) dπ hπ y hy, hCR]
  constructor <;> apply Complex.ext <;>
    simp [horizontalCoordinates, holVariation, component, structureB, structureA, pulledHiggs,
      realHiggs, ContinuousLinearEquiv.ofUnit, map_sub, Complex.div_ofNat_re, Complex.div_ofNat_im,
      smul_eq_mul] <;> ring

end NonlinearHodge.PaperGeometry.PeriodCoordinates
