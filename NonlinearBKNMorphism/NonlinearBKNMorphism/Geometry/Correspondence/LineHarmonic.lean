import NonlinearBKNMorphism.Geometry.Correspondence.PrincipalPluriharmonic

/-!
# The real trace along complex lines

For the flat connection d + 2α the Maurer–Cartan equation cancels the
mixed derivatives against the bracket on a complex line. As the Higgs
field is the negative of the linear part of α, the resulting complex
line equation is minus one quarter of the ordinary real trace.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian.PrincipalEquations

open Coupling Coupling.LocalField
open NzLean.DifferentialGeometry.Lemma232
open NzLean.ComplexGeometry.AssociatedBundle

universe u
variable {B D : Type u}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    {C : D → D → D} {α : B → B →ₗ[ℝ] D} {s : B}

local notation "𝕚" => Complex.I

private theorem double_half (w : D) : (2 : ℂ) • ((2 : ℝ)⁻¹ • w) = w := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp

private theorem double_higgs_derivative
    (hr : ∀ a, DifferentiableAt ℝ (fun t => α t a) s) (a b : B) :
    (2 : ℂ) • fderiv ℝ (higgs α a) s b =
      -(fderiv ℝ (fun t => α t a) s b - 𝕚 • fderiv ℝ (fun t => α t (𝕚 • a)) s b) := by
  have h := (((hr a).hasFDerivAt.sub
    ((hr (𝕚 • a)).hasFDerivAt.const_smul 𝕚)).const_smul ((2 : ℝ)⁻¹)).neg
  rw [show fderiv ℝ (higgs α a) s = _ from h.fderiv]
  exact (smul_neg _ _).trans (congrArg Neg.neg (double_half _))

private theorem four_delta_higgs
    (hr : ∀ a, DifferentiableAt ℝ (fun t => α t a) s) (a : B) :
    (4 : ℂ) • delta false (higgs α a) s a =
      -(fderiv ℝ (fun t => α t a) s a + fderiv ℝ (fun t => α t (𝕚 • a)) s (𝕚 • a)) +
      𝕚 • (fderiv ℝ (fun t => α t (𝕚 • a)) s a -
        fderiv ℝ (fun t => α t a) s (𝕚 • a)) := by
  have hd : (2 : ℂ) • delta false (higgs α a) s a =
      fderiv ℝ (higgs α a) s a + 𝕚 • fderiv ℝ (higgs α a) s (𝕚 • a) :=
    smul_inv_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0) _
  rw [show (4 : ℂ) = 2 * 2 by norm_num,mul_smul,hd,smul_add,smul_comm (2 : ℂ) 𝕚,
    double_higgs_derivative hr,double_higgs_derivative hr,smul_neg,smul_sub,
    smul_smul 𝕚 𝕚,Complex.I_mul_I,neg_one_smul,smul_sub]
  abel

private theorem four_line_bracket (hC : IsBilinearMap ℂ C)
    (mc : ∀ a b, fderiv ℝ (fun t => α t b) s a - fderiv ℝ (fun t => α t a) s b +
      (2 : ℕ) • C (α s a) (α s b) = 0) (a : B) :
    (4 : ℂ) • C (anti α a s) (higgs α a s) = 𝕚 • ((2 : ℕ) • C (α s a) (α s (𝕚 • a))) := by
  have hd (b : B) : C (α s b) (α s b) = 0 := by
    apply smul_right_injective D (two_ne_zero : (2 : ℂ) ≠ 0)
    simpa only [sub_self,zero_add,two_smul,add_zero] using mc b b
  have hs : C (α s (𝕚 • a)) (α s a) = -C (α s a) (α s (𝕚 • a)) := by
    have he := hd (𝕚 • a + a)
    rw [map_add,hC.add_left,hC.add_right,hC.add_right,hd,hd,zero_add,add_zero] at he
    exact eq_neg_of_add_eq_zero_left he
  have ha : (2 : ℂ) • anti α a s = α s a + 𝕚 • α s (𝕚 • a) := double_half _
  have hh : (2 : ℂ) • higgs α a s = (-1 : ℂ) • α s a + 𝕚 • α s (𝕚 • a) := by
    change (2 : ℂ) • -((2 : ℝ)⁻¹ • (α s a - 𝕚 • α s (𝕚 • a))) = _
    rw [smul_neg,double_half,neg_one_smul]
    abel
  rw [show (4 : ℂ) = 2 * 2 by norm_num,mul_smul,← hC.smul_left,← hC.smul_right,ha,hh]
  simp only [hC.add_left,hC.add_right,hC.smul_left,hC.smul_right,hd,hs,smul_zero]
  simp only [neg_one_smul,neg_neg,zero_add,add_zero,two_smul,smul_add]

/-- The off-diagonal derivatives cancel the bracket by flatness.
The same equation makes C alternating on the image of α. -/
theorem four_line_trace (hC : IsBilinearMap ℂ C)
    (hr : ∀ a, DifferentiableAt ℝ (fun t => α t a) s)
    (mc : ∀ a b, fderiv ℝ (fun t => α t b) s a - fderiv ℝ (fun t => α t a) s b +
      (2 : ℕ) • C (α s a) (α s b) = 0) (a : B) :
    (4 : ℂ) • (delta false (higgs α a) s a + C (anti α a s) (higgs α a s)) =
      -(fderiv ℝ (fun t => α t a) s a + fderiv ℝ (fun t => α t (𝕚 • a)) s (𝕚 • a)) := by
  rw [smul_add,four_delta_higgs hr,four_line_bracket hC mc,add_assoc,← smul_add,
    mc,smul_zero,add_zero]

theorem line_harmonic_iff (hC : IsBilinearMap ℂ C)
    (hr : ∀ a, DifferentiableAt ℝ (fun t => α t a) s)
    (mc : ∀ a b, fderiv ℝ (fun t => α t b) s a - fderiv ℝ (fun t => α t a) s b +
      (2 : ℕ) • C (α s a) (α s b) = 0) (a : B) :
    delta false (higgs α a) s a + C (anti α a s) (higgs α a s) = 0 ↔
      fderiv ℝ (fun t => α t a) s a + fderiv ℝ (fun t => α t (𝕚 • a)) s (𝕚 • a) = 0 := by
  have h := four_line_trace hC hr mc a
  constructor
  · intro e
    simpa only [e,smul_zero,neg_eq_zero] using h.symm
  · intro e
    apply smul_right_injective D (show (4 : ℂ) ≠ 0 by norm_num)
    simp only [h,e,smul_zero,neg_zero]

theorem pluriharmonic_iff_real (hC : IsBilinearMap ℂ C)
    (hr : ∀ a, DifferentiableAt ℝ (fun t => α t a) s)
    (mc : ∀ a b, fderiv ℝ (fun t => α t b) s a - fderiv ℝ (fun t => α t a) s b +
      (2 : ℕ) • C (α s a) (α s b) = 0) :
    (∀ a, delta false (higgs α a) s a + C (anti α a s) (higgs α a s) = 0) ↔
      ∀ a, fderiv ℝ (fun t => α t a) s a + fderiv ℝ (fun t => α t (𝕚 • a)) s (𝕚 • a) = 0 :=
  forall_congr' (line_harmonic_iff hC hr mc)

theorem At.of_line_harmonic (hC : IsBilinearMap ℂ C)
    (hr : ∀ a, DifferentiableAt ℝ (fun t => α t a) s)
    (σ : D →ₗ⋆[ℂ] D) (hσ : ∀ a, σ (α s a) = -α s a)
    (hσC : ∀ x y, σ (C x y) = C (σ x) (σ y))
    (mc : ∀ a b, fderiv ℝ (fun t => α t b) s a - fderiv ℝ (fun t => α t a) s b +
      (2 : ℕ) • C (α s a) (α s b) = 0)
    (hc : ∀ a b, C (higgs α a s) (higgs α b s) = 0)
    (hp : ∀ a, fderiv ℝ (fun t => α t a) s a + fderiv ℝ (fun t => α t (𝕚 • a)) s (𝕚 • a) = 0) :
    At C α s :=
  At.of_pluriharmonic hC hr σ hσ hσC mc hc ((pluriharmonic_iff_real hC hr mc).mpr hp)

end NonlinearBKNMorphism.Graphs.Hamiltonian.PrincipalEquations
