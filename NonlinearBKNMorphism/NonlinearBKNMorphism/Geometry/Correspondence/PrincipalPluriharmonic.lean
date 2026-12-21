import NonlinearBKNMorphism.Geometry.Correspondence.PrincipalEquations
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Principal equations from flatness and pluriharmonicity

In a flat gauge write the second flat connection as d + 2α. Project
its Maurer–Cartan equation onto type (0,2). The compact conjugation
at the point identifies the two type components, hence commutation
of the Higgs fields also gives commutation of the antiholomorphic
components. Polarization of the line equation produces the remaining
mixed tensor equation.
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

private theorem anti_coeff (α : B → B →ₗ[ℝ] D) (a t : B) :
    anti α a t = coeff01 (α t a) (α t (𝕚 • a)) := by
  change (2 : ℝ)⁻¹ • (α t a + 𝕚 • α t (𝕚 • a)) = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp [coeff01]

private theorem higgs_coeff (α : B → B →ₗ[ℝ] D) (a t : B) :
    higgs α a t = -coeff10 (α t a) (α t (𝕚 • a)) := by
  change -((2 : ℝ)⁻¹ • (α t a - 𝕚 • α t (𝕚 • a))) = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp [coeff10]

private theorem deriv_anti (hr : ∀ a, DifferentiableAt ℝ (fun t => α t a) s)
    (a b : B) :
    fderiv ℝ (anti α b) s a =
      coeff01 (fderiv ℝ (fun t => α t b) s a)
        (fderiv ℝ (fun t => α t (𝕚 • b)) s a) := by
  have h := ((hr b).hasFDerivAt.add
    ((hr (𝕚 • b)).hasFDerivAt.const_smul 𝕚)).const_smul ((2 : ℂ)⁻¹)
  rw [show anti α b = (fun t => (2 : ℂ)⁻¹ • (α t b + 𝕚 • α t (𝕚 • b))) from
    funext (anti_coeff α b)]
  exact DFunLike.congr_fun h.fderiv a

private theorem exchange_coeff (w x y z : D) :
    coeff01 (coeff01 w x) (coeff01 y z) = coeff01 (coeff01 w y) (coeff01 x z) := by
  simp only [coeff01,smul_comm 𝕚 ((2 : ℂ)⁻¹),smul_add]
  abel

private theorem coeff_add_two (w x y z : D) :
    coeff01 (w + (2 : ℕ) • x) (y + (2 : ℕ) • z) =
      coeff01 w y + (2 : ℕ) • coeff01 x z := by
  simp only [coeff01,two_smul,smul_add]
  abel

private theorem coeff_left (hC : IsBilinearMap ℂ C) (u v w : D) :
    coeff01 (C u w) (C v w) = C (coeff01 u v) w := by
  rw [coeff01, coeff01, hC.smul_left, hC.add_left, hC.smul_left]

private theorem coeff_right (hC : IsBilinearMap ℂ C) (u v w : D) :
    coeff01 (C u v) (C u w) = C u (coeff01 v w) := by
  rw [coeff01, coeff01, hC.smul_right, hC.add_right, hC.smul_right]

/-- The (0,2) part of the flatness equation of d + 2α. -/
theorem maurerCartan_anti (hC : IsBilinearMap ℂ C)
    (hr : ∀ a, DifferentiableAt ℝ (fun t => α t a) s)
    (mc : ∀ a b, fderiv ℝ (fun t => α t b) s a - fderiv ℝ (fun t => α t a) s b +
      (2 : ℕ) • C (α s a) (α s b) = 0) (a b : B) :
    delta false (anti α b) s a + (2 : ℕ) • C (anti α a s) (anti α b s) =
      delta false (anti α a) s b := by
  have m (u v : B) : fderiv ℝ (fun t => α t v) s u + (2 : ℕ) • C (α s u) (α s v) =
      fderiv ℝ (fun t => α t u) s v := by
    rw [← sub_eq_zero, add_sub_right_comm]
    exact mc u v
  have m₁ (u v : B) : fderiv ℝ (anti α v) s u + (2 : ℕ) • C (α s u) (anti α v s) =
      delta false (fun t => α t u) s v := by
    have e := congrArg₂ coeff01 (m u v) (m u (𝕚 • v))
    rw [coeff_add_two,coeff_right hC,← deriv_anti hr,← anti_coeff] at e
    exact e
  have e := congrArg₂ coeff01 (m₁ a b) (m₁ (𝕚 • a) b)
  rw [coeff_add_two,coeff_left hC,← anti_coeff] at e
  refine e.trans ?_
  change coeff01 (coeff01 _ _) (coeff01 _ _) =
    coeff01 (fderiv ℝ (anti α a) s b) (fderiv ℝ (anti α a) s (𝕚 • b))
  rw [deriv_anti hr,deriv_anti hr,exchange_coeff]

/-- Compact conjugation need only hold at the chosen point. -/
theorem conjugate_higgs (σ : D →ₗ⋆[ℂ] D) (hσ : ∀ a, σ (α s a) = -α s a) (a : B) :
    σ (higgs α a s) = anti α a s := by
  rw [higgs_coeff,anti_coeff]
  simp [coeff10,coeff01,map_smulₛₗ,hσ,sub_eq_add_neg,smul_neg]
  rw [show (starRingEnd ℂ) 2 = 2 by rw [← one_add_one_eq_two,map_add,map_one], add_comm]

theorem commuting_anti (σ : D →ₗ⋆[ℂ] D) (hσ : ∀ a, σ (α s a) = -α s a)
    (hσC : ∀ x y, σ (C x y) = C (σ x) (σ y))
    (hc : ∀ a b, C (higgs α a s) (higgs α b s) = 0) (a b : B) :
    C (anti α a s) (anti α b s) = 0 := by
  rw [← conjugate_higgs σ hσ,← conjugate_higgs σ hσ,← hσC,hc,map_zero]

private theorem polarize {T : B → B → D}
    (ha : ∀ a b c, T (a+b) c = T a c + T b c)
    (hb : ∀ a b c, T a (b+c) = T a b + T a c)
    (hl : ∀ a b, T (𝕚 • a) b = 𝕚 • T a b)
    (hr : ∀ a b, T a (𝕚 • b) = -(𝕚 • T a b))
    (h : ∀ a, T a a = 0) (a b : B) : T a b = 0 := by
  have cross (u v : B) : T u v + T v u = 0 := by
    have e := h (u+v)
    rwa [ha,hb,hb,h,h,zero_add,add_zero] at e
  have e := cross (𝕚 • a) b
  rw [hl,hr,← sub_eq_add_neg,sub_eq_zero] at e
  have eq : T a b = T b a := smul_right_injective D Complex.I_ne_zero e
  apply smul_right_injective D (two_ne_zero : (2 : ℂ) ≠ 0)
  change (2 : ℂ) • T a b = (2 : ℂ) • (0 : D)
  rw [smul_zero,two_smul]
  simpa only [← eq] using cross a b

private theorem delta_I (f : B → D) (s v : B) :
    delta false f s (𝕚 • v) = -(𝕚 • delta false f s v) := by
  change coeff01 (fderiv ℝ f s (𝕚 • v)) (fderiv ℝ f s (𝕚 • 𝕚 • v)) =
    -(𝕚 • coeff01 (fderiv ℝ f s v) (fderiv ℝ f s (𝕚 • v)))
  rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
  rw [coeff01,coeff01,smul_comm 𝕚 ((2 : ℂ)⁻¹),← smul_neg,smul_add 𝕚,
    smul_smul 𝕚 𝕚,Complex.I_mul_I,neg_one_smul,smul_neg]
  exact congrArg (fun w : D => (2 : ℂ)⁻¹ • w) (by abel)

private theorem delta_smul_I {f : B → D} (hf : DifferentiableAt ℝ f s) (v : B) :
    delta false (𝕚 • f) s v = 𝕚 • delta false f s v := by
  unfold delta
  rw [fderiv_const_smul hf]
  change coeff01 (𝕚 • fderiv ℝ f s v) (𝕚 • fderiv ℝ f s (𝕚 • v)) =
    𝕚 • coeff01 (fderiv ℝ f s v) (fderiv ℝ f s (𝕚 • v))
  rw [coeff01, coeff01, smul_comm 𝕚 ((2 : ℂ)⁻¹), smul_add 𝕚]

/-- The mixed equation follows from its evaluation on every complex
line, by the sesquilinear polarization identity. -/
theorem holomorphic_of_lines (hC : IsBilinearMap ℂ C)
    (hr : ∀ a, DifferentiableAt ℝ (fun t => α t a) s)
    (hp : ∀ a, delta false (higgs α a) s a + C (anti α a s) (higgs α a s) = 0)
    (a b : B) : delta false (higgs α a) s b + C (anti α b s) (higgs α a s) = 0 := by
  have dh (v : B) : DifferentiableAt ℝ (higgs α v) s :=
    (((hr v).sub ((hr (𝕚 • v)).const_smul 𝕚)).const_smul ((2 : ℝ)⁻¹)).neg
  refine polarize (T := fun u v => delta false (higgs α u) s v +
    C (anti α v s) (higgs α u s)) ?_ ?_ ?_ ?_ hp a b
  · intro u v w
    have he : higgs α (u+v) = (fun t => higgs α u t + higgs α v t) := by
      funext t
      simp only [higgs,map_add,neg_add]
    rw [he,delta_additive false (dh u) (dh v),hC.add_right]
    abel
  · intro u v w
    have he : anti α (v+w) s = anti α v s + anti α w s := map_add (minusPart (α s)) v w
    rw [he,hC.add_left,delta,smul_add,map_add,map_add,splitC_add]
    unfold delta
    abel
  · intro u v
    have he : higgs α (𝕚 • u) = 𝕚 • higgs α u := by
      funext t
      simp only [higgs,map_smul,Pi.smul_apply,smul_neg]
    rw [he,delta_smul_I (dh u),Pi.smul_apply,hC.smul_right,smul_add]
  · intro u v
    have he : anti α (𝕚 • v) s = (-𝕚) • anti α v s := by
      simp [anti,map_smulₛₗ]
    rw [delta_I,he,hC.smul_left,neg_smul,smul_add,neg_add]

/-- From flatness, commutation and the line equations to all three
principal equations. Only complex bilinearity of the bracket is used.
The conjugation need not be given on a neighborhood of the point. -/
theorem At.of_pluriharmonic (hC : IsBilinearMap ℂ C)
    (hr : ∀ a, DifferentiableAt ℝ (fun t => α t a) s)
    (σ : D →ₗ⋆[ℂ] D) (hσ : ∀ a, σ (α s a) = -α s a)
    (hσC : ∀ x y, σ (C x y) = C (σ x) (σ y))
    (mc : ∀ a b, fderiv ℝ (fun t => α t b) s a - fderiv ℝ (fun t => α t a) s b +
      (2 : ℕ) • C (α s a) (α s b) = 0)
    (hc : ∀ a b, C (higgs α a s) (higgs α b s) = 0)
    (hp : ∀ a, delta false (higgs α a) s a + C (anti α a s) (higgs α a s) = 0) :
    At C α s := by
  refine At.of_components hr ?_ (holomorphic_of_lines hC hr hp) hc
  intro a b
  have h := commuting_anti σ hσ hσC hc a b
  have hm := maurerCartan_anti hC hr mc a b
  rw [h,smul_zero,add_zero] at hm
  rw [h,hm,sub_self,zero_add]

end NonlinearBKNMorphism.Graphs.Hamiltonian.PrincipalEquations
