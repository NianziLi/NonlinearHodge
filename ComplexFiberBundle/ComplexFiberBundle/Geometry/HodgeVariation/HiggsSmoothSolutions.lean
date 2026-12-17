import ComplexFiberBundle.Geometry.HodgeVariation.HiggsCoefficientResidual

noncomputable section
open Set Filter
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.HiggsEquation
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

open LieAlgebra
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open Complex

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {Y : Type*} [TopologicalSpace Y] {C : GroupFrame G L n} {P : Principal C j Y}


def operator (v : smoothPairs P) : PrincipalOperator P :=
  PrincipalOperator.build P (higgsFactor • v.val.1)
    (form_iff_mem.mpr ((forms P.adjoint star).smul_mem _ v.property.1))

theorem operator_coeff (v : smoothPairs P) :
    (operator v).coeff = higgsFactor • v.val.1 :=
  PrincipalOperator.coeff_build _ _ _

def field (H : FixedPair P) (v : smoothPairs P) := H.phi + v.val.2

theorem field_form (H : FixedPair P) (v : smoothPairs P) :
    GlobalForm P id (field H v) :=
  form_iff_mem.mpr ((forms P.adjoint id).add_mem (form_iff_mem.mp H.form) v.property.2)

def increment (H : FixedPair P) (S : CurveSolution P) : smoothPairs P :=
  ⟨(((2 : ℂ) * I) • S.D.coeff, S.phi - H.phi),
    (forms P.adjoint star).smul_mem _ (form_iff_mem.mp S.D.regular),
    (forms P.adjoint id).sub_mem (form_iff_mem.mp S.form) (form_iff_mem.mp H.form)⟩

theorem increment_operator (H : FixedPair P) (S : CurveSolution P) :
    operator (increment H S) = S.D := by
  apply PrincipalOperator.ext
  rw [operator_coeff]
  have h : higgsFactor * ((2:ℂ) * I) = 1 :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) I_ne_zero)
  change higgsFactor • (((2:ℂ) * I) • S.D.coeff) = _
  rw [smul_smul,h,one_smul]

theorem increment_field (H : FixedPair P) (S : CurveSolution P) :
    field H (increment H S) = S.phi := by
  change H.phi + (S.phi - H.phi) = S.phi
  abel

theorem field_bar (H : FixedPair P) (v : smoothPairs P) (z : Site j) :
    DbarAt (field H v z.1) z.2 (dPsi P z v) := by
  have hh : DbarAt (H.phi z.1) z.2 0 := by
    intro l
    rw [map_zero]
    exact ScalarBar.ofHol ((asField H).hol z.1 z.2 z.2.property l)
  have hd := hh.add (dPsi_spec v z)
  rw [zero_add] at hd
  exact hd

/-- No parameter family is needed. This is the nonlinear equation
at the actual principal operator reconstructed in a holomorphic frame. -/
theorem residual_iff (H : FixedPair P) (v : smoothPairs P) :
    residual H v = 0 ↔
      ∀ x i, x ∈ (j.e i).source → DbarAt (field H v i) (j.e i x)
        (-⁅(operator v).coeff i (j.e i x),field H v i (j.e i x)⁆) := by
  have e (z : Site j) : residual H v z = 0 ↔
      dPsi P z v = -⁅(operator v).coeff z.1 z.2,field H v z.1 z.2⁆ := by
    rw [operator_coeff]
    change dPsi P z v + ⁅connection P z v,H.phi z.1 z.2⁆ +
        ⁅connection P z v,psi P z v⁆ = 0 ↔
      dPsi P z v = -⁅connection P z v,H.phi z.1 z.2 + psi P z v⁆
    rw [add_assoc,add_eq_zero_iff_eq_neg,lie_add]
  constructor
  · intro h x i hi
    let z : Site j := ⟨i,j.e i x,(j.e i).map_source hi⟩
    have hd := field_bar H v z
    rw [(e z).mp (congrFun h z)] at hd
    exact hd
  · intro h
    funext z
    apply (e z).mpr
    have hh := h ((j.e z.1).symm z.2) z.1 ((j.e z.1).map_target z.2.property)
    rw [(j.e z.1).right_inv z.2.property] at hh
    exact bar_unique (field_bar H v z) hh

theorem increment_residual (H : FixedPair P) (S : CurveSolution P) :
    residual H (increment H S) = 0 := by
  rw [residual_iff,increment_operator,increment_field]
  exact S.solves

def solution (H : FixedPair P) (v : smoothPairs P) (h : residual H v = 0) :
    CurveSolution P where
  D := operator v
  phi := field H v
  form := field_form H v
  solves := (residual_iff H v).mp h

theorem increment_solution (H : FixedPair P) (v : smoothPairs P) (h : residual H v = 0) :
    increment H (solution H v h) = v := by
  apply Subtype.ext
  apply Prod.ext
  · change ((2:ℂ) * I) • (operator v).coeff = v.val.1
    have he : ((2:ℂ)*I) * higgsFactor = 1 := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) I_ne_zero)
    rw [operator_coeff,smul_smul,he,one_smul]
  · change H.phi + v.val.2 - H.phi = v.val.2
    abel

private theorem solution_ext {S T : CurveSolution P}
    (hD : S.D = T.D) (hF : S.phi = T.phi) : S = T := by
  cases S
  cases T
  congr

/-- The genuine smooth principal solution locus is the zero locus of
the explicit linear-plus-quadratic polynomial on all smooth pairs. -/
def solutionEquiv (H : FixedPair P) :
    CurveSolution P ≃ {v : smoothPairs P // residual H v = 0} where
  toFun S := ⟨increment H S,increment_residual H S⟩
  invFun v := solution H v.val v.property
  left_inv S := solution_ext (increment_operator H S) (increment_field H S)
  right_inv v := Subtype.ext (increment_solution H v.val v.property)

theorem coefficient_increment (H : FixedPair P) (S : CurveSolution P)
    (i : ι) (z : ℂ) :
    H.phi i z + ((solutionEquiv H S).val.val.2 i z) = S.phi i z :=
  congrFun (congrFun (increment_field H S) i) z


theorem increment_reference (H : FixedPair P) : increment H (reference H) = 0 := by
  have he : (reference H).D.coeff = 0 :=
    Classical.choose_spec (((fixedCurveDolbeaultJets H).1 (0 : Table ι L)
      (GlobalForm.zero P star)).exists)
  apply Subtype.ext
  apply Prod.ext
  · change ((2:ℂ) * I) • (reference H).D.coeff = 0
    rw [he,smul_zero]
  · exact sub_self H.phi

def kernelEquiv (H : FixedPair P) :
    (linearPart H).ker ≃ₗ[ℂ] cycles (asField H) where
  toFun v := ⟨v.val.val,(kernel_iff H v.val).mp v.property⟩
  invFun u :=
    let v : smoothPairs P := ⟨u.val,u.property.1,u.property.2.1⟩
    ⟨v,(kernel_iff H v).mpr u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def evaluation (P : Principal C j Y) (z : Site j) :
    smoothPairs P →ₗ[ℂ] (Fin n → ℂ) :=
  C.B.equivFun.toLinearMap.comp (psi P z)

/-- Polynomial coordinates and evaluation before Hilbert completion.
The same complex linear evaluation is used on the nonlinear solution
space and on the infinitesimal kernel. -/
theorem smooth_polynomial_model (H : FixedPair P) :
    ∃ (e : CurveSolution P ≃ {v : smoothPairs P //
        linearPart H v + quadraticPart P v v = 0})
      (k : (linearPart H).ker ≃ₗ[ℂ] cycles (asField H)),
      (e (reference H)).val = 0 ∧
      (∀ S, (e S).val.val = (((2:ℂ) * I) • S.D.coeff,S.phi - H.phi)) ∧
      (∀ v, (k v).val = v.val.val) ∧
      (∀ v : smoothPairs P, ∀ t : ℂ,
        residual H (t • v) = t • linearPart H v + t^2 • quadraticPart P v v) ∧
      ∀ z : Site j,
        (∀ S, C.B.equivFun (H.phi z.1 z.2) + evaluation P z (e S).val =
          C.B.equivFun (S.phi z.1 z.2)) ∧
        ∀ v : (linearPart H).ker, evaluation P z v.val = C.B.equivFun ((k v).val.2 z.1 z.2) := by
  refine ⟨solutionEquiv H,kernelEquiv H,increment_reference H,fun _ => rfl,
    fun _ => rfl,?_,?_⟩
  · intro v t
    simp only [residual,map_smul,LinearMap.smul_apply,smul_smul,pow_two]
  · intro z
    refine ⟨fun S => ?_,fun _ => rfl⟩
    rw [← coefficient_increment H S z.1 z.2,map_add]
    rfl

end ComplexFiberBundle.Geometry.HodgeVariation.HiggsEquation
end
