import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinChernSingerVariation
import ComplexFiberBundle.Geometry.Hitchin.Variation.JointDeformation
import Mathlib.Algebra.Lie.Basic

/-! # The joint holomorphicity equation and its differential -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

open HitchinSlice
open scoped ContDiff

variable {H K Z F V M U Y : Type*}
  [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {adj : H ≃ₛₗ[starRingEnd ℂ] K}

variable {D : GaugeDeformationComplex (Z := Z) (F := F) adj}

/-- On a complex curve evaluation on mixed tangent vectors detects
the exterior bracket. Two inputs of (1,0) type give zero in both
terms of the mixed evaluation. -/
theorem pureBracket_zero_of_mixedEvaluation
    {X : Type*} {Plus Minus A : X → Type*}
    [∀ x, LieRing (A x)] [∀ x, LieAlgebra ℂ (A x)]
    (bracket : U →L[ℂ] U →L[ℂ] Y)
    (evaluate : Y →ₗ[ℂ] (∀ x, Plus x → Minus x → A x))
    (faithful : Function.Injective evaluate)
    (positive : U → ∀ x, Plus x → A x) (negative : U → ∀ x, Minus x → A x)
    (mixed : ∀ f g x v w, evaluate (bracket f g) x v w =
      ⁅positive f x v, negative g x w⁆ - ⁅negative f x w, positive g x v⁆)
    (f g : U) (hf : ∀ x w, negative f x w = 0) (hg : ∀ x w, negative g x w = 0) :
    bracket f g = 0 := by
  apply faithful
  funext x v w
  rw [map_zero, mixed, hf, hg, lie_zero, zero_lie, sub_zero]
  rfl

/-- Interpret the fixed reference connection, exterior bracket and
mixed components in normed form spaces. The last field is the
vanishing of the (2,0) bracket on a curve. -/
structure JointHolomorphicityModel (C : JointDeformation D V M) (U Y : Type*)
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup Y] [NormedSpace ℂ Y] where
  exterior : U →L[ℂ] Y
  bracket : U →L[ℂ] U →L[ℂ] Y
  oneForm : H × K →ₗ[ℂ] U
  twoForm : F →ₗ[ℂ] Y
  reference : K
  fixed_component : ∀ (β : H) (ψ : K),
    twoForm (D.doubleOne (β, ψ)) = exterior (oneForm (0, ψ)) +
      bracket ((1 / (2 * Complex.I)) • oneForm (β, 0)) (oneForm (0, reference))
  beltrami_component : ∀ μ,
    twoForm (D.primeOne (C.beltramiHiggs μ)) = exterior (oneForm (C.beltramiHiggs μ))
  pure_bracket : ∀ ψ, bracket (oneForm (0, ψ)) (oneForm (0, reference)) = 0

namespace JointHolomorphicityModel

variable {C : JointDeformation D V M} (B : JointHolomorphicityModel C U Y)

/-- The equation d_{A+a} Φ = 0 in affine connection coordinates.
The linear term uses the reference connection A. -/
def equation (offset φ : U) : Y :=
  B.exterior φ + B.bracket offset φ

def connectionVelocity (β : H) : U :=
  (1 / (2 * Complex.I)) • B.oneForm (β, adj β)

def higgsVelocity (ψ : K) (μ : M) : U :=
  B.oneForm (0, ψ) + B.oneForm (C.beltramiHiggs μ)

/-- The (1,0) component of the Chern–Singer variation contributes no
bracket term with the reference Higgs field. -/
theorem jointResidual_eq (β : H) (ψ : K) (μ : M) :
    B.exterior (B.higgsVelocity ψ μ) +
        B.bracket (B.connectionVelocity β) (B.oneForm (0, B.reference)) =
      B.twoForm (C.residual ((β, ψ), μ)) := by
  rw [C.residual_apply, map_add, B.fixed_component, B.beltrami_component]
  unfold higgsVelocity connectionVelocity
  have split : (β, adj β) = (β, 0) + (0, adj β) := by simp
  rw [split, map_add B.oneForm, smul_add]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    B.pure_bracket, smul_zero, add_zero]
  abel

section Derivative

variable [NormedSpace ℝ U] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ U] [IsScalarTower ℝ ℂ Y]

/-- The directional derivative in the joint configuration chart.
Only the two reference-coordinate identifications of the Dolbeault
operators enter the mixed-component calculation. -/
theorem equation_hasDerivAt
    {offset φ : ℝ → U} (offset_zero : offset 0 = 0) (higgs_zero : φ 0 = B.oneForm (0, B.reference))
    {β : H} {ψ : K} {μ : M}
    (connection_derivative : HasDerivAt offset (B.connectionVelocity β) 0)
    (higgs_derivative : HasDerivAt φ (B.higgsVelocity ψ μ) 0) :
    HasDerivAt (fun t => B.equation (offset t) (φ t)) (B.twoForm (C.residual ((β, ψ), μ))) 0 := by
  let b := B.bracket.bilinearRestrictScalars ℝ
  have dBracket := (b.hasFDerivAt.comp_hasDerivAt (0 : ℝ) connection_derivative).hasFDerivAt.clm_apply
    higgs_derivative.hasFDerivAt
  have dExterior := (B.exterior.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) higgs_derivative
  have d := dExterior.add dBracket.hasDerivAt
  refine d.congr_deriv ?_
  simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.toSpanSingleton_apply_one, ContinuousLinearMap.one_apply, one_smul]
  change B.exterior (B.higgsVelocity ψ μ) +
    (b (offset 0) (B.higgsVelocity ψ μ) + b (B.connectionVelocity β) (φ 0)) =
      B.twoForm (C.residual ((β, ψ), μ))
  rw [offset_zero, higgs_zero, map_zero, ContinuousLinearMap.zero_apply, zero_add]
  exact B.jointResidual_eq β ψ μ

/-- The Fréchet derivative is the complex-linear joint residual when
the bounded chart operators realize the two geometrically computed
first variations. -/
theorem equation_hasFDerivAt
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P]
    (coordinates : P →ₗ[ℂ] (H × K) × M) (linearization : P →L[ℂ] Y)
    (residual_coordinates : ∀ p, linearization p = B.twoForm (C.residual (coordinates p)))
    {offset φ : P → U} (offset_zero : offset 0 = 0) (higgs_zero : φ 0 = B.oneForm (0, B.reference))
    {connectionDerivative higgsDerivative : P →L[ℝ] U}
    (connection_derivative : HasFDerivAt offset connectionDerivative 0)
    (higgs_derivative : HasFDerivAt φ higgsDerivative 0)
    (connection_formula : ∀ p, connectionDerivative p = B.connectionVelocity (coordinates p).1.1)
    (higgs_formula : ∀ p, higgsDerivative p = B.higgsVelocity (coordinates p).1.2 (coordinates p).2) :
    HasFDerivAt (fun p => B.equation (offset p) (φ p)) linearization 0 := by
  let b := B.bracket.bilinearRestrictScalars ℝ
  have dBracket := (b.hasFDerivAt.comp (0 : P) connection_derivative).clm_apply higgs_derivative
  have dExterior := (B.exterior.restrictScalars ℝ).hasFDerivAt.comp (0 : P) higgs_derivative
  have d := dExterior.add dBracket
  refine hasFDerivAt_of_restrictScalars ℝ (d.congr_fderiv ?_) rfl
  apply ContinuousLinearMap.ext
  intro p
  change B.exterior (higgsDerivative p) +
      (b (offset 0) (higgsDerivative p) + b (connectionDerivative p) (φ 0)) = linearization p
  rw [offset_zero, higgs_zero, map_zero, ContinuousLinearMap.zero_apply, zero_add,
    connection_formula, higgs_formula, residual_coordinates]
  exact B.jointResidual_eq (coordinates p).1.1 (coordinates p).1.2 (coordinates p).2

/-- In the pointwise Chern–Singer and Higgs charts, the two first
variations used by the residual calculation follow from the chart
formulas. The continuous comparison reads the form coefficients
in the chosen normed realization. -/
theorem equation_hasDerivAt_beltrami_chart
    {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]
    (compare : (E →L[ℝ] A) →L[ℂ] U) (adjoint : A →L[ℝ] A)
    (j m : E →L[ℝ] E) (φ b ψ : E →L[ℝ] A)
    (kind : IsHiggsType j φ)
    (β : H) (ψComponent : K) (μ : M)
    (reference_formula : compare φ = B.oneForm (0, B.reference))
    (beta_formula : compare b = B.oneForm (β, 0))
    (adjoint_formula : compare (adjoint.comp b) = B.oneForm (0, adj β))
    (psi_formula : compare ψ = B.oneForm (0, ψComponent))
    (contraction_formula : compare (higgsTypeCorrection φ m) = B.oneForm (C.beltramiHiggs μ)) :
    HasDerivAt (fun t : ℝ => B.equation
      (compare (chernSingerOffset adjoint (beltramiVerticalChart j (t • m) (t • b))))
      (compare (beltramiHiggsTypeChart j (t • m) (φ + t • ψ))))
      (B.twoForm (C.residual ((β, ψComponent), μ))) 0 := by
  apply B.equation_hasDerivAt
  · simp [beltramiVerticalChart]
  · simpa [beltramiHiggsTypeChart, beltramiShift] using! reference_formula
  · have d := (compare.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (chernSingerOffset_chart_hasDerivAt adjoint j m b)
    refine d.congr_deriv ?_
    change compare ((1 / (2 * Complex.I)) • (b + adjoint.comp b)) = _
    rw [map_smul, map_add, beta_formula, adjoint_formula, ← map_add]
    simp [connectionVelocity]
  · have d := (compare.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (beltramiHiggsTypeChart_hasDerivAt (m := m) kind ψ)
    refine d.congr_deriv ?_
    change compare (ψ + higgsTypeCorrection φ m) = _
    rw [map_add, psi_formula, contraction_formula]
    rfl

/-- In a normed realization of the joint chart, the complex-linear
residual is obtained by differentiating the Chern–Singer and Higgs
chart formulas. The comparison identities specify the normalized
coefficients and the residual space. -/
theorem equation_hasFDerivAt_beltrami_chart
    {E A P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P] [IsScalarTower ℝ ℂ P]
    (compare : (E →L[ℝ] A) →L[ℂ] U) (adjoint : A →L[ℝ] A)
    (j : E →L[ℝ] E) (φ : E →L[ℝ] A) (kind : IsHiggsType j φ)
    (m : P →L[ℝ] (E →L[ℝ] E)) (β ψ : P →L[ℝ] (E →L[ℝ] A))
    (coordinates : P →ₗ[ℂ] (H × K) × M) (linearization : P →L[ℂ] Y)
    (reference_formula : compare φ = B.oneForm (0, B.reference))
    (beta_formula : ∀ p, compare (β p) = B.oneForm ((coordinates p).1.1, 0))
    (adjoint_formula : ∀ p, compare (adjoint.comp (β p)) = B.oneForm (0, adj (coordinates p).1.1))
    (psi_formula : ∀ p, compare (ψ p) = B.oneForm (0, (coordinates p).1.2))
    (contraction_formula : ∀ p,
      compare (higgsTypeCorrection φ (m p)) = B.oneForm (C.beltramiHiggs (coordinates p).2))
    (residual_coordinates : ∀ p, linearization p = B.twoForm (C.residual (coordinates p))) :
    HasFDerivAt (fun p => B.equation
      (compare (chernSingerOffset adjoint (beltramiVerticalChart j (m p) (β p))))
      (compare (beltramiHiggsTypeChart j (m p) (φ + ψ p)))) linearization 0 := by
  let read := compare.restrictScalars ℝ
  let connection := fun p => compare (chernSingerOffset adjoint (beltramiVerticalChart j (m p) (β p)))
  let higgs := fun p => compare (beltramiHiggsTypeChart j (m p) (φ + ψ p))
  have connectionD : HasFDerivAt connection (read.comp ((chernSingerOffset adjoint).comp β)) 0 := by
    let args := m.prod β
    have outer : HasFDerivAt
        (fun p : (E →L[ℝ] E) × (E →L[ℝ] A) => beltramiVerticalChart j p.1 p.2)
        (ContinuousLinearMap.snd ℝ (E →L[ℝ] E) (E →L[ℝ] A)) (args 0) := by
      rw [map_zero]
      exact beltramiVerticalChart_hasFDerivAt j
    have d := outer.comp (0 : P) args.hasFDerivAt
    have h := (chernSingerOffset adjoint).hasFDerivAt.comp (0 : P) d
    exact read.hasFDerivAt.comp (0 : P) h
  let correction : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] A) :=
    (1 / (2 * Complex.I)) • ContinuousLinearMap.compL ℝ E E A φ
  let args := m.prod ψ
  have higgsD : HasFDerivAt higgs (read.comp ((correction.coprod (ContinuousLinearMap.id ℝ _)).comp args)) 0 := by
    have outer : HasFDerivAt
        (fun p : (E →L[ℝ] E) × (E →L[ℝ] A) => beltramiHiggsTypeChart j p.1 (φ + p.2))
        (correction.coprod (ContinuousLinearMap.id ℝ _)) (args 0) := by
      rw [map_zero]
      exact beltramiHiggsTypeChart_hasFDerivAt kind
    exact read.hasFDerivAt.comp (0 : P) (outer.comp (0 : P) args.hasFDerivAt)
  refine B.equation_hasFDerivAt coordinates linearization residual_coordinates
    ?_ ?_ connectionD higgsD ?_ ?_
  · simp [connection, beltramiVerticalChart]
  · simpa [higgs, beltramiHiggsTypeChart, beltramiShift] using! reference_formula
  · intro p
    change compare ((1 / (2 * Complex.I)) • (β p + adjoint.comp (β p))) = _
    rw [map_smul, map_add, beta_formula, adjoint_formula, ← map_add]
    simp [connectionVelocity]
  · intro p
    change compare (higgsTypeCorrection φ (m p) + ψ p) = _
    rw [map_add, psi_formula, contraction_formula, add_comm]
    rfl

end Derivative

end JointHolomorphicityModel

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
