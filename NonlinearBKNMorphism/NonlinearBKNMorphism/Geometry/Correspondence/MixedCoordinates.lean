import NonlinearBKNMorphism.Geometry.Correspondence.CoordinatePair

/-!
# Real differential identities of the local harmonic coefficients

Expand the vanishing mixed bracket on each patch using the horizontal
fields over a and I a.  The vertical coefficients already satisfy the
fiberwise Cauchy–Riemann equation by definition.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian.CoordinatePair

open Coupling LocalField TopologicalSpace

universe u v
variable {B F : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Opens (B × F)} {ι : Type v}
    (d : CoordinatePair U ι) {t : B × F}

attribute [local instance 100] LieRing.ofAssociativeRing

theorem theta_regular (i : ι) (b : B) :
    LocalField.Regular U (fun y => (d.coefficients i).theta y b) :=
  (linearPart d.R b i).property.1

theorem theta_cr (i : ι) (ht : t ∈ U) (b : B) (w : F) :
    fderiv ℝ (fun y => (d.coefficients i).theta y b) t (0,Complex.I • w) =
      Complex.I • fderiv ℝ (fun y => (d.coefficients i).theta y b) t (0,w) :=
  (d.theta_regular i b).cr t ht w

theorem commuting_fderiv (h : d.Harmonic) (i : ι) (ht : t ∈ U) (a b : B) :
    fderiv ℝ (fun y => (d.coefficients i).theta y b) t (0,(d.coefficients i).theta t a) -
      fderiv ℝ (fun y => (d.coefficients i).theta y a) t (0,(d.coefficients i).theta t b) = 0 := by
  nontriviality F
  have he := d.commuting i ht h a b
  change ⁅projectable 0 0 (linearPart d.R a), projectable 0 0 (linearPart d.R b)⁆ = 0 at he
  rw [bracket_lie, map_eq_zero_iff _ injective_vertical] at he
  have hf := congrArg (fun Z : ι → functions U => (Z i).val t) he
  change (bracket 0 0 (linearPart d.R a) (linearPart d.R b) i).val t = 0 at hf
  rw [bracket_val _ _ _ _ i ht] at hf
  exact hf

/-- The (0,1) horizontal component commutes with a Higgs generator,
written as an identity of full real derivatives on the product. -/
theorem mixed_fderiv (h : d.Harmonic) (i : ι) (ht : t ∈ U) (a b : B) :
    fderiv ℝ (fun y => (d.coefficients i).theta y b) t
        (Complex.I • a,(d.Γ (Complex.I • a) i).val t) -
      Complex.I • fderiv ℝ (fun y => (d.coefficients i).theta y b) t (a,(d.Γ a i).val t) =
    fderiv ℝ (d.Γ (Complex.I • a) i).val t (0,(d.coefficients i).theta t b) -
      Complex.I • fderiv ℝ (d.Γ a i).val t (0,(d.coefficients i).theta t b) := by
  nontriviality F
  let H := LocalField.horizontal d.Γ
  let Z := linearPart d.R b
  have he := d.mixed i ht h (Complex.I • a) b
  change ⁅(2 : ℝ)⁻¹ • (H (Complex.I • a) + Complex.I • H (Complex.I • Complex.I • a)),
    d.φ b⁆ = 0 at he
  have hr (v : fields U ι) : (2 : ℝ)⁻¹ • v = (2 : ℂ)⁻¹ • v := by
    simpa using (Complex.coe_smul (2 : ℝ)⁻¹ v).symm
  rw [smul_smul Complex.I Complex.I,Complex.I_mul_I,neg_one_smul,map_neg,smul_neg,
    ← sub_eq_add_neg,hr,smul_lie,smul_eq_zero_iff_right (by norm_num : (2 : ℂ)⁻¹ ≠ 0),
    sub_lie,smul_lie] at he
  change ⁅projectable (Complex.I • a) 0 (d.Γ (Complex.I • a)),projectable 0 0 Z⁆ -
    Complex.I • ⁅projectable a 0 (d.Γ a),projectable 0 0 Z⁆ = 0 at he
  rw [bracket_lie,bracket_lie,← map_smul,← map_sub,map_eq_zero_iff _ injective_vertical] at he
  have hf := congrArg (fun T : ι → functions U => (T i).val t) he
  change (bracket (Complex.I • a) 0 (d.Γ (Complex.I • a)) Z i).val t -
    Complex.I • (bracket a 0 (d.Γ a) Z i).val t = 0 at hf
  rw [bracket_val _ _ _ _ i ht,bracket_val _ _ _ _ i ht,smul_sub,
    sub_sub_sub_comm,sub_eq_zero] at hf
  exact hf

end NonlinearBKNMorphism.Graphs.Hamiltonian.CoordinatePair
