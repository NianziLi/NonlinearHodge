import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleNativeReconstruction

/-! # Reconstruction by differences of the native splittings

The complex-linear parts of the two real lifts differ by twice the
Higgs field. Their conjugate-linear parts cancel.
-/

noncomputable section

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 1400000

universe u
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {x : D.total.carrier}

/-- Twice the complex-linear projection of a real splitting. -/
theorem two_nativeHolPart_apply (L : NativeLift D x) (μ : S.model) :
    (2 : ℝ) • (nativeHolPart D x L).val μ = L.val μ - Complex.I • L.val (Complex.I • μ) := by
  rw [two_smul, ← two_smul ℂ]
  change (2 : ℂ) • ((2 : ℂ)⁻¹ • (L.val μ - Complex.I • L.val (Complex.I • μ))) = _
  rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

namespace NativeReconstruction.Laws

variable {r : NativeReconstruction D x} (h : r.Laws)
include h

/-- The Gauss–Manin lift minus the symplectic lift has two contributions,
the Higgs field and the conjugate-linear part of the Gauss–Manin lift. -/
theorem gm_difference_dbar (μ : S.model) :
    Splittings.difference r.symplectic r.gm μ = (2 : ℝ) •
      (verticalHiggs D x μ + (show NativeVertical D x from
        Splittings.difference (nativeHolPart D x r.gm) r.gm μ)) := by
  erw [h.gm_difference, h.dbar, ← h.dolbeault, h.tangent.anticommute, sub_eq_add_neg]

/-- Express the symplectic lift directly by the Gauss–Manin lift and Θ. -/
theorem symplectic_apply (μ : S.model) :
    r.symplectic.val μ = -(Complex.I • r.gm.val (Complex.I • μ)) - (2 : ℝ) • D.theta x μ := by
  have hd := congrArg Subtype.val (h.gm_difference_dbar μ)
  change r.gm.val μ - r.symplectic.val μ = (2 : ℝ) •
    (D.theta x μ + (r.gm.val μ - (nativeHolPart D x r.gm).val μ)) at hd
  rw [smul_add, smul_sub, two_nativeHolPart_apply, two_smul, two_smul] at hd
  calc
    r.symplectic.val μ = r.gm.val μ - (r.gm.val μ - r.symplectic.val μ) := (sub_sub_cancel _ _).symm
    _ = _ := by rw [hd, two_smul]; abel

/-- Recover Θ from the two real lifts, without choosing a frame. -/
theorem theta_eq_half_difference (μ : S.model) :
    D.theta x μ = (2 : ℝ)⁻¹ • (-(Complex.I • r.gm.val (Complex.I • μ)) - r.symplectic.val μ) := by
  rw [h.symplectic_apply, sub_sub_cancel, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- The complex-linear part of the symplectic lift differs from the
complex-linear part of the Gauss–Manin lift by minus twice Θ. -/
theorem holPart_symplectic (μ : S.model) :
    (nativeHolPart D x r.symplectic).val μ =
      (nativeHolPart D x r.gm).val μ - (2 : ℝ) • D.theta x μ := by
  have thetaI : D.theta x (Complex.I • μ) = Complex.I • D.theta x μ :=
    (D.theta x).map_smul Complex.I μ
  apply smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0)
  dsimp only
  erw [two_nativeHolPart_apply, smul_sub, two_nativeHolPart_apply, h.symplectic_apply,
    h.symplectic_apply, smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul,
    map_neg, smul_neg, neg_neg, thetaI, smul_sub, smul_smul Complex.I Complex.I,
    Complex.I_mul_I, neg_one_smul, smul_comm Complex.I (2 : ℝ), smul_smul Complex.I Complex.I,
    Complex.I_mul_I, neg_one_smul, smul_neg, two_smul ℝ ((2 : ℝ) • D.theta x μ)]
  abel

/-- The complex-linear parts alone suffice to recover the Higgs field. -/
theorem theta_eq_half_holPart_difference (μ : S.model) :
    D.theta x μ = (2 : ℝ)⁻¹ •
      ((nativeHolPart D x r.gm).val μ - (nativeHolPart D x r.symplectic).val μ) := by
  rw [h.holPart_symplectic, sub_sub_cancel, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

end NativeReconstruction.Laws

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
