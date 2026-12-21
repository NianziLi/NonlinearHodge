import NonlinearBKNMorphism.Cohomology.Dolbeault.LocalDolbeault

/-! # The degree-zero Dolbeault kernel in normed complex coordinates -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.LocalDolbeault

open Complex

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

/-- A real continuous differential whose antiholomorphic part vanishes
commutes with the complex structure. -/
theorem map_I_of_antiPart_eq_zero (L : E →L[ℝ] F) (h : antiPart L = 0) (v : E) :
    L (I • v) = I • L v := by
  have hv : (2 : ℂ)⁻¹ • (L v + I • L (I • v)) = 0 := by
    have evalZero := congrArg (fun A : E →L[ℝ] F => A v) h
    simpa only [antiPart_apply, ContinuousLinearMap.zero_apply] using evalZero
  have hs : L v + I • L (I • v) = 0 :=
    (smul_eq_zero.mp hv).resolve_left (inv_ne_zero (by norm_num))
  have hs' := congrArg (fun w : F => I • w) hs
  change I • (L v + I • L (I • v)) = I • (0 : F) at hs'
  rw [smul_add, smul_smul, I_mul_I, neg_one_smul, smul_zero, ← sub_eq_add_neg] at hs'
  exact (sub_eq_zero.mp hs').symm

/-- A real differential commuting with multiplication by i is complex-linear. -/
def complexDifferential (L : E →L[ℝ] F) (h : antiPart L = 0) : E →L[ℂ] F := by
  let lift : E →ₗ[ℂ] F :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := by
        intro c v
        change L (c • v) = c • L v
        have realScalar (r : ℝ) (w : E) :
            L ((r : ℂ) • w) = (r : ℂ) • L w := by
          calc
            _ = L (r • w) := congrArg L (RCLike.real_smul_eq_coe_smul (K := ℂ) r w).symm
            _ = r • L w := L.map_smul r w
            _ = _ := RCLike.real_smul_eq_coe_smul (K := ℂ) r (L w)
        calc
          L (c • v) = L ((((c.re : ℂ) + (c.im : ℂ) * I)) • v) := by rw [Complex.re_add_im]
          _ = ((c.re : ℂ) + (c.im : ℂ) * I) • L v := by
            simp only [add_smul, mul_smul, map_add, realScalar, map_I_of_antiPart_eq_zero L h]
          _ = c • L v := by rw [Complex.re_add_im] }
  exact ⟨lift, L.continuous⟩

/-- The Cauchy–Riemann criterion for a real differentiable function. -/
theorem differentiableAt_of_dbar_eq_zero {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (h : dbar f x = 0) : DifferentiableAt ℂ f x := by
  let L := complexDifferential (fderiv ℝ f x) h
  refine ⟨L, hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_⟩
  have hr := hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt
  exact hr

theorem differentiableAt_iff_dbar_eq_zero {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℂ f x ↔ dbar f x = 0 :=
  ⟨dbar_eq_zero_of_differentiableAt, differentiableAt_of_dbar_eq_zero hf⟩

end NonlinearHodge.PaperGeometry.LocalDolbeault
