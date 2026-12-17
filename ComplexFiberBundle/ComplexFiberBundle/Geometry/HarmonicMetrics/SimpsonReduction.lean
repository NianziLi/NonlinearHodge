import ComplexFiberBundle.Geometry.ChernConnections.ChernConnection
import ComplexFiberBundle.Geometry.HolomorphicConnections.PseudoCurvature
import Mathlib.Tactic.Module

/-! # The principal and nonlinear Simpson operators in a unitary chart

The real form determines conjugation and both summands of the connection.
All coefficients below use the real coordinates of a (1,0) direction.
-/

noncomputable section
namespace NonlinearHodge.PaperGeometry.SimpsonReduction
open Complex ChernConnection

variable {L : Type*} [AddCommGroup L] [Module ℝ L] [Module ℂ L] [IsScalarTower ℝ ℂ L]
variable (K : Submodule ℝ L) (direct : ∀ b : K, I • b.val ∈ K → b = 0)
  (spans : Function.Surjective (sumMap K))

/-- A compact real form gives the decomposition of every coefficient as a+i b. -/
def decompose : L ≃ₗ[ℝ] K × K :=
  (LinearEquiv.ofBijective (sumMap K) ⟨sumMap_injective K direct, spans⟩).symm

def conjugation : L →ₗ[ℝ] L :=
  (sumMap K).comp (((LinearMap.fst ℝ K K).prod (-(LinearMap.snd ℝ K K))).comp
    (decompose K direct spans).toLinearMap)

@[simp] theorem conjugation_sum (a b : K) :
    conjugation K direct spans (sumMap K (a,b)) = sumMap K (a,-b) := by
  change sumMap K (_, _) = _
  have h : decompose K direct spans (sumMap K (a,b)) = (a,b) :=
    (LinearEquiv.ofBijective (sumMap K) ⟨sumMap_injective K direct, spans⟩).symm_apply_apply _
  simp [conjugation, h]

theorem conjugation_involutive : Function.Involutive (conjugation K direct spans) := by
  intro z
  obtain ⟨⟨a,b⟩, rfl⟩ := spans z
  simp

private theorem I_sum (a b : K) : I • sumMap K (a,b) = sumMap K (-b,a) := by
  change I • (a.val + I • b.val) = (-b).val + I • a.val
  rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, Submodule.coe_neg, add_comm]

theorem conjugation_I (z : L) :
    conjugation K direct spans (I • z) = -(I • conjugation K direct spans z) := by
  obtain ⟨⟨a,b⟩, rfl⟩ := spans z
  rw [I_sum, conjugation_sum, conjugation_sum, I_sum, neg_neg]
  change (-b).val + I • (-a).val = -(b.val + I • a.val)
  simp [add_comm]

variable {B : Type*} [AddCommGroup B] [Module ℂ B] [Module ℝ B] 

/-- The (1,0) coefficient of a real-linear connection form in the direction v. -/
def plus (A : B →ₗ[ℝ] L) (v : B) : L := (1/2 : ℝ) • (A v - I • A (I • v))

/-- The (0,1) coefficient, evaluated on the conjugate direction. -/
def minus (A : B →ₗ[ℝ] L) (v : B) : L := (1/2 : ℝ) • (A v + I • A (I • v))

/-- The unitary and self-adjoint parts of the connection in a K-frame. -/
def unitaryPart (A : B →ₗ[ℝ] L) : B →ₗ[ℝ] L :=
  (1/2 : ℝ) • (A + (conjugation K direct spans).comp A)

def selfAdjointPart (A : B →ₗ[ℝ] L) : B →ₗ[ℝ] L :=
  (1/2 : ℝ) • (A - (conjugation K direct spans).comp A)

omit [Module ℂ B] in
theorem decompose_connection (A : B →ₗ[ℝ] L) :
    unitaryPart K direct spans A + selfAdjointPart K direct spans A = A := by
  unfold unitaryPart selfAdjointPart
  module

private theorem conjugate_minus (A : B →ₗ[ℝ] L) (v : B) :
    conjugation K direct spans (minus A v) =
      plus ((conjugation K direct spans).comp A) v := by
  simp [plus, minus, conjugation_I, sub_eq_add_neg]

/-- In a K-frame the Chern (1,0) coefficient is obtained by conjugating
the (0,1) coefficient of the flat connection. -/
def chernPlus (A : B →ₗ[ℝ] L) (v : B) : L := conjugation K direct spans (minus A v)

/-- The two operators produced by the Simpson mechanism have exactly the
principal coefficients φ = ψ^(1,0) and A_K^(0,1). Compact conjugation
acts by minus the identity on i𝔨, giving the minus in the second component. -/
theorem simpson_coefficients (A : B →ₗ[ℝ] L) (v : B) :
    (1/2 : ℝ) • (plus A v - chernPlus K direct spans A v) =
      plus (selfAdjointPart K direct spans A) v ∧
    minus A v + conjugation K direct spans (plus (selfAdjointPart K direct spans A) v) =
      minus (unitaryPart K direct spans A) v := by
  let c := conjugation K direct spans
  have cinv (x : L) : c (c x) = x := conjugation_involutive K direct spans x
  have cI (x : L) : c (I • x) = -(I • c x) := conjugation_I K direct spans x
  constructor
  · rw [chernPlus, conjugate_minus]
    simp only [plus, selfAdjointPart, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      smul_comm I (1/2 : ℝ), smul_sub]
    module
  · change minus A v + c (plus ((1/2 : ℝ) • (A - c.comp A)) v) =
      minus ((1/2 : ℝ) • (A + c.comp A)) v
    simp only [plus, minus, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.comp_apply, map_smul, map_sub, cI, cinv, smul_comm I (1/2 : ℝ),
      smul_add, smul_sub]
    module


section HiggsEquations
open PseudoCurvature

variable {T P N : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedSpace ℂ T] [IsScalarTower ℝ ℂ T]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P] [IsScalarTower ℝ ℂ P]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedSpace ℂ N] [IsScalarTower ℝ ℂ N]
  [Bracket P P] [Bracket N N]
  (K₀ : Submodule ℝ P) (hK : ∀ b : K₀, I • b.val ∈ K₀ → b = 0)
  (hSpan : Function.Surjective (sumMap K₀))
  (τ : P →L[ℂ] N) (hτ : ∀ a b : P, τ ⁅a,b⁆ = ⁅τ a, τ b⁆)
  (A : T → T →ₗ[ℝ] P)

/-- Connection difference in the Simpson prescription, after the infinitesimal action. -/
def nonlinearTheta (v x : T) : N :=
  τ ((1/2 : ℝ) • (plus (A x) v - chernPlus K₀ hK hSpan (A x) v))

/-- The (0,1) operator obtained by subtracting the adjoint Higgs coefficient. -/
def nonlinearDbar (v x : T) : N :=
  τ (minus (A x) v + conjugation K₀ hK hSpan (plus (selfAdjointPart K₀ hK hSpan (A x)) v))

def phi (v x : T) : P := plus (selfAdjointPart K₀ hK hSpan (A x)) v
def unitaryMinus (v x : T) : P := minus (unitaryPart K₀ hK hSpan (A x)) v

omit [IsScalarTower ℝ ℂ T] [NormedSpace ℝ N] [IsScalarTower ℝ ℂ N] [Bracket P P] [Bracket N N] in
theorem nonlinearTheta_eq (v : T) :
    nonlinearTheta K₀ hK hSpan τ A v = τ ∘ phi K₀ hK hSpan A v :=
  funext fun x => congrArg τ (simpson_coefficients K₀ hK hSpan (A x) v).1

omit [IsScalarTower ℝ ℂ T] [NormedSpace ℝ N] [IsScalarTower ℝ ℂ N] [Bracket P P] [Bracket N N] in
theorem nonlinearDbar_eq (v : T) :
    nonlinearDbar K₀ hK hSpan τ A v = τ ∘ unitaryMinus K₀ hK hSpan A v :=
  funext fun x => congrArg τ (simpson_coefficients K₀ hK hSpan (A x) v).2

include hτ in
/-- In a unitary chart the three Higgs equations for the principal data
imply all three equations for the operators computed by the nonlinear
Simpson prescription. -/
theorem associated_higgs_equations (x u v : T)
    (smoothPhi : DifferentiableAt ℝ (phi K₀ hK hSpan A u) x)
    (smoothU : DifferentiableAt ℝ (unitaryMinus K₀ hK hSpan A u) x)
    (smoothV : DifferentiableAt ℝ (unitaryMinus K₀ hK hSpan A v) x)
    (commutes : ⁅phi K₀ hK hSpan A u x, phi K₀ hK hSpan A v x⁆ = 0)
    (hMixed : mixed (phi K₀ hK hSpan A u) (unitaryMinus K₀ hK hSpan A v) x v = 0)
    (h02 : zeroTwo (unitaryMinus K₀ hK hSpan A u) (unitaryMinus K₀ hK hSpan A v) x u v = 0) :
    ⁅nonlinearTheta K₀ hK hSpan τ A u x, nonlinearTheta K₀ hK hSpan τ A v x⁆ = 0 ∧
    mixed (nonlinearTheta K₀ hK hSpan τ A u) (nonlinearDbar K₀ hK hSpan τ A v) x v = 0 ∧
    zeroTwo (nonlinearDbar K₀ hK hSpan τ A u) (nonlinearDbar K₀ hK hSpan τ A v) x u v = 0 := by
  simp only [nonlinearTheta_eq, nonlinearDbar_eq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Function.comp_apply, ← hτ, commutes, map_zero]
  · rw [mixed_associated τ hτ smoothPhi, hMixed, map_zero]
  · rw [zeroTwo_associated τ hτ smoothU smoothV, h02, map_zero]

end HiggsEquations
end NonlinearHodge.PaperGeometry.SimpsonReduction
