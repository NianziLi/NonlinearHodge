import NonlinearBKNMorphism.Examples.Sections.HorizontalLeaves
import NonlinearBKNMorphism.Examples.Subfibrations.EllipticConic
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Flat but non-Higgs sections of the product elliptic fibration

Example 4.18. We differentiate on the quotient, take the two Wirtinger
components of the actual vertical connection derivative, and calculate
both shifted operators on all real tangent directions. The translation
field fails the Hamiltonian condition on the quotient itself.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.Square
open Complex Filter Topology Set MeasureTheory
open Sections
open scoped Manifold ContDiff ComplexConjugate
local notation "R" => 𝓘(ℝ, ℂ)
local notation "C" => 𝓘(ℂ, ℂ)

/-- The square period projection has identity derivative in the quotient atlas. -/
theorem covering_derivative (x : ℂ) :
    HasMFDerivAt R R π x (ContinuousLinearMap.id ℝ ℂ) := by
  let y := (covering.surjective (π x)).choose
  have hy : π x ∈ (chart y).source := mem_chart_source ℂ (π x)
  obtain ⟨c,hc⟩ := chart_translation _ _ hy
  exact ⟨covering.continuous.continuousAt,
    (((hasFDerivAt_id x).add_const c).congr_of_eventuallyEq hc).hasFDerivWithinAt⟩

/-- A Hamiltonian potential for a constant translation on the *quotient*.
The sign is fixed by dH = -ι_X ω. -/
def HasPotential (a : ℂ) : Prop :=
  ∃ H : Torus → ℝ, MDifferentiable R 𝓘(ℝ,ℝ) H ∧
    ∀ (p : Torus) (v : ℂ), (mfderiv R 𝓘(ℝ,ℝ) H p v : ℝ) = -area a v

theorem real_translation_not_hamiltonian : ¬ HasPotential 1 := by
  rintro ⟨H,hH,ha⟩
  apply translation_not_hamiltonian
  refine ⟨H,?_⟩
  intro x
  have h := ((hH (π x)).hasMFDerivAt.comp x (covering_derivative x)).hasFDerivAt
  have he : (mfderiv R 𝓘(ℝ,ℝ) H (π x) : ℂ →L[ℝ] ℝ) = -imCLM := by
    apply ContinuousLinearMap.ext
    intro v
    exact (ha (π x) v).trans (contraction_translation v)
  rw [← he]
  exact h

open Bochner.ProductLine in
theorem translation_isometry (a p : Torus) (v w : ℂ) :
    let Tₐ : ℂ →L[ℝ] ℂ := mfderiv R R (fun s : Torus ↦ s+a) p
    ‖Tₐ v‖ = ‖v‖ ∧ Square.area (Tₐ v) (Tₐ w) = Square.area v w := by
  rw [translate_derivative]
  exact ⟨rfl,rfl⟩

/-- The vertical derivative for the unshifted product connection. -/
def verticalU (s : Torus) (v : ℂ) : ℂ :=
  (realDerivative graphSection (graphConnection 0) s v).val.2

theorem verticalU_eq (s : Torus) (v : ℂ) : verticalU s v = conj v - v := by
  rw [verticalU,product_derivative]
  exact lift_apply v

def theta (v : ℂ) := -v
def thetaBar (v : ℂ) := -conj (theta v)

theorem plus_shift (v : ℂ) : theta v + thetaBar v = lift v := by
  simp [theta,thetaBar,lift_apply]
  abel

def Dprime (s : Torus) (v : ℂ) :=
  Bochner.part10 Bochner.ProductLine.J (verticalU s) v - thetaBar v

def Ddouble (s : Torus) (v : ℂ) :=
  Bochner.part01 Bochner.ProductLine.J (verticalU s) v - theta v

theorem operator_values (s : Torus) (v : ℂ) :
    Dprime s v = -v - conj v ∧ Ddouble s v = conj v + v := by
  simp only [Dprime,Ddouble,Bochner.part10,Bochner.part01,verticalU_eq,
    Bochner.ProductLine.J_eval, smul_eq_mul,theta,thetaBar,map_neg,map_mul,conj_I,
    Complex.real_smul,ofReal_inv,ofReal_ofNat]
  constructor
  · linear_combination (v + conj v) / 2 * Complex.I_mul_I
  · linear_combination -(v + conj v) / 2 * Complex.I_mul_I

theorem derivative_shifted (s : Torus) (v : ℂ) :
    (realDerivative graphSection (graphConnection lift) s v).val =
      (0,Dprime s v + Ddouble s v) := by
  rw [realDerivative_apply, graph_du]
  change (v,lift v) - (v,lift v) = _
  rw [sub_self, (operator_values s v).1, (operator_values s v).2]
  exact Prod.ext rfl (by change (0 : ℂ) = _; ring)

theorem non_higgs_operator (s : Torus) : Ddouble s ≠ 0 := by
  intro h
  have he := (operator_values s 1).2
  rw [h] at he
  norm_num at he

/-- The constant one-form `dy` and the potential `x dy` on the covering plane. -/
def dy : ℂ [⋀^Fin 1]→L[ℝ] ℝ := ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ 0 imCLM

def areaPrimitive : ℂ →L[ℝ] ℂ [⋀^Fin 1]→L[ℝ] ℝ := reCLM.smulRight dy

def areaForm : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin areaPrimitive

theorem areaForm_apply (v w : ℂ) : areaForm ![v,w] = area v w := by
  rw [areaForm,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  change ((-1:ℤ)^0) • (v.re * w.im) + ((-1:ℤ)^1) • (w.re * v.im) = _
  simp [area,sub_eq_add_neg,mul_comm]

def totalForm : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  areaForm.compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℂ ℂ)

theorem total_eval (v w : ℂ × ℂ) : totalForm ![v,w] = area v.2 w.2 := by
  rw [← areaForm_apply]
  change areaForm (fun i ↦ (![v,w] i).2) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem total_closed :
    extDeriv (fun _ : ℂ × ℂ ↦ totalForm) = 0 := by
  funext z
  rw [extDeriv, (hasFDerivAt_const totalForm z).fderiv]
  apply ContinuousAlternatingMap.ext
  intro v
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

theorem total_transition (x y : Torus × Torus) (hy : y ∈ (chartAt (ℂ × ℂ) x).source) :
    totalForm.compContinuousLinearMap
      (fderiv ℝ ((chartAt (ℂ × ℂ) x) ∘ (chartAt (ℂ × ℂ) y).symm)
        (chartAt (ℂ × ℂ) y y)) = totalForm := by
  rw [product_transition _ _ hy]
  rfl

theorem positive_area (v : ℂ) (hv : v ≠ 0) : 0 < areaForm ![v,I*v] := by
  rw [areaForm_apply]
  change 0 < Bochner.ProductLine.area v (I*v)
  rw [DegreeChange.area_complex]
  exact pow_pos (norm_pos_iff.mpr hv) 2

theorem horizontal_iff (v : ℂ × ℂ) :
    (∀ w : ℂ, totalForm ![v,(0,w)] = 0) ↔ v.2 = 0 := by
  simp_rw [total_eval]
  constructor
  · intro h
    by_contra hn
    have hp := positive_area v.2 hn
    rw [areaForm_apply] at hp
    exact hp.ne' (h (I*v.2))
  · intro he w
    simp [he,area]

def realTranslations := Submodule.span ℝ ({(1:ℂ)} : Set ℂ)

theorem real_form (z : ℂ) : z ∈ realTranslations ↔ conj z = z := by
  rw [realTranslations,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a,rfl⟩
    simp [Complex.real_smul]
  intro h
  refine ⟨z.re,?_⟩
  apply Complex.ext <;> simp [Complex.real_smul, Complex.conj_eq_iff_im.mp h]

theorem complexification (z : ℂ) :
    ∃ a ∈ realTranslations, ∃ b ∈ realTranslations, z = a + I * b := by
  refine ⟨↑z.re,(real_form _).mpr (by simp),↑z.im,(real_form _).mpr (by simp),?_⟩
  rw [mul_comm I,Complex.re_add_im]

theorem higgs_type : Differentiable ℂ theta ∧ ∀ v, thetaBar v = conj v := by
  constructor
  · exact differentiable_id.neg
  · intro v
    simp [thetaBar,theta]

theorem local_higgs (v w : ℂ) :
    Differentiable ℂ (fun _ : ℂ × ℂ ↦ theta v) ∧
    VectorField.lieBracket ℂ (fun _ : ℂ ↦ theta v) (fun _ ↦ theta w) = 0 ∧
    VectorField.lieBracket ℂ (fun _ : ℂ ↦ theta v) (fun _ ↦ thetaBar w) = 0 := by
  refine ⟨differentiable_const _,?_⟩
  constructor <;> funext x <;> simp [VectorField.lieBracket]

theorem curvature (A : ℂ →L[ℝ] ℂ) (p : ℂ × ℂ) (v w : ℂ) :
    Linearization.RealChart.curvature (fun _ ↦ A) (fun _ ↦ v) (fun _ ↦ w) p = 0 := by
  have h (a : ℂ) : Linearization.RealChart.lift (fun _ ↦ A) (fun _ ↦ a) =
      fun _ : ℂ × ℂ ↦ A a := rfl
  rw [Linearization.RealChart.curvature,h,h,(hasFDerivAt_const (A w) p).fderiv,
    (hasFDerivAt_const (A v) p).fderiv]
  simp [Linearization.RealChart.lift,VectorField.lieBracket]

theorem both_curvatures (p : ℂ × ℂ) (v w : ℂ) :
    Linearization.RealChart.curvature (fun _ ↦ (0 : ℂ →L[ℝ] ℂ)) (fun _ ↦ v) (fun _ ↦ w) p = 0 ∧
    Linearization.RealChart.curvature (fun _ ↦ lift) (fun _ ↦ v) (fun _ ↦ w) p = 0 :=
  ⟨curvature _ _ _ _,curvature _ _ _ _⟩

theorem induced_connection (q : Torus × Torus) (v : ℂ) :
    let H : ℂ × ℂ := (graphConnection 0).lift q v
    (∀ w : ℂ, totalForm ![H,(0,w)] = 0) ∧
    ((graphConnection lift).lift q v : ℂ × ℂ) = H + ((0:ℂ),theta v + thetaBar v) := by
  constructor
  · exact (horizontal_iff (v,(0:ℂ))).mpr rfl
  · change (v,lift v) = (v,(0 : ℂ)) + ((0:ℂ),theta v + thetaBar v)
    rw [plus_shift]
    simp

theorem global_example418 :
    ¬ HasPotential 1 ∧
    Sections.IsFlat graphSection (graphConnection lift) ∧
    ∀ s, ¬ (torusComponents s).IsHiggs ∧
      Ddouble s ≠ 0 ∧
      ∀ v, Dprime s v = -v - conj v ∧ Ddouble s v = conj v + v ∧
        Dprime s v + Ddouble s v = 0 := by
  refine ⟨real_translation_not_hamiltonian,flatSection,fun s ↦
    ⟨flat_section_not_higgs.2 s,non_higgs_operator s,fun v ↦ ?_⟩⟩
  obtain ⟨h₁,h₂⟩ := operator_values s v
  exact ⟨h₁,h₂,by rw [h₁,h₂]; ring⟩

end NonlinearBKNMorphism.Examples.Square
