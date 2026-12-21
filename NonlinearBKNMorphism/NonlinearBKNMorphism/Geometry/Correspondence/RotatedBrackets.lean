import NonlinearBKNMorphism.Geometry.Correspondence.OperatorBrackets

/-!
# Three bracket tests on the complex model

Rotation of both horizontal fields gives the vanishing (0,2) component.
The mixed identity requires holomorphicity only for the vertical field.
Commutation of holomorphic fields is independent of scalar restriction.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian.PseudoFlat

open Filter VectorField
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {z : E} {A A' B B' : E → E}

theorem rotating (ha : DifferentiableAt ℝ A z) (hb : DifferentiableAt ℝ B z)
    (ea : A' =ᶠ[𝓝 z] fun t => Complex.I • A t)
    (eb : B' =ᶠ[𝓝 z] fun t => Complex.I • B t) :
    lieBracket ℝ A B z - lieBracket ℝ A' B' z +
      Complex.I • (lieBracket ℝ A' B z + lieBracket ℝ A B' z) = 0 := by
  have da := ea.fderiv_eq (𝕜 := ℝ) |>.trans (ha.hasFDerivAt.const_smul Complex.I).fderiv
  have db := eb.fderiv_eq (𝕜 := ℝ) |>.trans (hb.hasFDerivAt.const_smul Complex.I).fderiv
  simp only [lieBracket,da,db,ea.eq_of_nhds,eb.eq_of_nhds,smul_apply,
    smul_add,smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul]
  abel

theorem mixed_model (ha : DifferentiableAt ℝ A z) (hb : DifferentiableAt ℂ B z)
    (ea : A' =ᶠ[𝓝 z] fun t => Complex.I • A t) :
    lieBracket ℝ A B z + Complex.I • lieBracket ℝ A' B z = 0 := by
  have da := ea.fderiv_eq (𝕜 := ℝ) |>.trans (ha.hasFDerivAt.const_smul Complex.I).fderiv
  have db := (hb.hasFDerivAt.restrictScalars ℝ).fderiv
  simp only [lieBracket,da,db,ea.eq_of_nhds,smul_apply,
    ContinuousLinearMap.coe_restrictScalars',map_smul,smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul]
  abel

theorem commutes (ha : DifferentiableAt ℂ A z) (hb : DifferentiableAt ℂ B z)
    (h : lieBracket ℂ A B z = 0) : lieBracket ℝ A B z = 0 := by
  rw [lieBracket,(ha.hasFDerivAt.restrictScalars ℝ).fderiv,
    (hb.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact h

end NonlinearBKNMorphism.Graphs.Hamiltonian.PseudoFlat
