import ComplexFiberBundle.Geometry.Hitchin.Variation.JointDeformation
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-! # The Beltrami contraction as a fixed-curve deformation -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

/-- On a complex curve, the values of a Higgs field at a point lie on a
single line in the adjoint fiber and therefore commute. -/
theorem lie_higgs_values_eq_zero
    {L A : Type*} [AddCommGroup L] [Module ℂ L] [LieRing A] [LieAlgebra ℂ A]
    (rank : Module.finrank ℂ L = 1) (φ : L →ₗ[ℂ] A) (a b : L) (c d : ℂ) :
    ⁅c • φ a, d • φ b⁆ = 0 := by
  obtain ⟨v, _, spans⟩ := finrank_eq_one_iff'.1 rank
  obtain ⟨u, rfl⟩ := spans a
  obtain ⟨w, rfl⟩ := spans b
  simp only [map_smul, smul_lie, lie_smul, lie_self, smul_zero]

namespace JointDeformation

variable {H K Z F V M : Type*}
  [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  {adj : H ≃ₛₗ[starRingEnd ℂ] K}
  {D : GaugeDeformationComplex (Z := Z) (F := F) adj} (C : JointDeformation D V M)

/-- The connection component of the field in Theorems 1.16 and 6.32 is
a Dolbeault cocycle. The two evaluation identities interpret the
fixed-curve operator of CTW Lemma 4.9 and the normalized contraction.
Evaluation on mixed tangent vectors must detect the zero residual. -/
theorem beltramiHiggs_closed
    {X : Type*} {Plus Minus A : X → Type*}
    [∀ x, AddCommGroup (Plus x)] [∀ x, Module ℂ (Plus x)]
    [∀ x, AddCommGroup (Minus x)] [∀ x, Module ℂ (Minus x)]
    [∀ x, LieRing (A x)] [∀ x, LieAlgebra ℂ (A x)]
    (rank : ∀ x, Module.finrank ℂ (Plus x) = 1)
    (φ : ∀ x, Plus x →ₗ[ℂ] A x)
    (beltrami : M → ∀ x, Minus x →ₗ[ℂ] Plus x)
    (evaluate : F →ₗ[ℂ] (∀ x, Plus x → Minus x → A x))
    (faithful : Function.Injective evaluate)
    (evaluateConnection : H → ∀ x, Minus x → A x)
    (factor : ℂ)
    (dolbeault : ∀ β x a b, evaluate (D.doubleOne (β, 0)) x a b =
      ⁅factor • φ x a, evaluateConnection β x b⁆)
    (higgsComponent : ∀ μ, (C.beltramiHiggs μ).2 = 0)
    (contractionValue : ∀ μ x b, evaluateConnection (C.beltramiHiggs μ).1 x b =
      (1 / (2 * Complex.I)) • φ x (beltrami μ x b))
    (μ : M) : D.doubleOne (C.beltramiHiggs μ) = 0 := by
  apply faithful
  funext x a b
  have pair : C.beltramiHiggs μ = ((C.beltramiHiggs μ).1, 0) :=
    Prod.ext rfl (higgsComponent μ)
  rw [map_zero]
  calc
    evaluate (D.doubleOne (C.beltramiHiggs μ)) x a b =
        evaluate (D.doubleOne ((C.beltramiHiggs μ).1, 0)) x a b :=
      congrArg (fun p => evaluate (D.doubleOne p) x a b) pair
    _ = ⁅factor • φ x a, (1 / (2 * Complex.I)) • φ x (beltrami μ x b)⁆ := by
      rw [dolbeault, contractionValue]
    _ = 0 := lie_higgs_values_eq_zero (rank x) (φ x) a (beltrami μ x b) _ _

/-- Insert the fixed-curve cocycle with zero Beltrami tangent. -/
theorem thetaJoint_residual_eq_zero {μ : M}
    (closed : D.doubleOne (C.beltramiHiggs μ) = 0) :
    C.residual (C.beltramiHiggs μ, 0) = 0 := by
  simp [closed]

/-- The change induced by an exact Beltrami differential is a gauge
direction with zero vector-field component. -/
theorem thetaJoint_of_curveGauge (v : V) :
    (C.beltramiHiggs (C.curveGauge v), 0) = C.gauge (C.vectorHiggs v, 0) := by
  simp [C.contraction]

/-- The Beltrami contraction on cohomology. CTW Remark 4.11 identifies
the image of an exact Beltrami differential with a Dolbeault boundary. -/
def thetaOnCurveH1 (closed : ∀ μ, D.doubleOne (C.beltramiHiggs μ) = 0) :
    C.CurveH1 →ₗ[ℂ] FixedH1 D :=
  (LinearMap.range C.curveGauge).liftQ
    ((fixedBoundaries D).mkQ.comp (C.beltramiHiggs.codRestrict (LinearMap.ker D.doubleOne) closed))
    (by
      rintro _ ⟨v, rfl⟩
      change (fixedBoundaries D).mkQ ⟨C.beltramiHiggs (C.curveGauge v), _⟩ = 0
      apply (Submodule.Quotient.mk_eq_zero (fixedBoundaries D)).2
      exact ⟨C.vectorHiggs v, Subtype.ext (C.contraction v).symm⟩)

@[simp] theorem thetaOnCurveH1_mk
    (closed : ∀ μ, D.doubleOne (C.beltramiHiggs μ) = 0) (μ : M) :
    C.thetaOnCurveH1 closed ((LinearMap.range C.curveGauge).mkQ μ) =
      (fixedBoundaries D).mkQ ⟨C.beltramiHiggs μ, closed μ⟩ := rfl

/-- On joint cohomology the field is vertical over the curve. -/
theorem thetaOnCurveH1_vertical
    (closed : ∀ μ, D.doubleOne (C.beltramiHiggs μ) = 0) (m : C.CurveH1) :
    C.projectH1 (C.includeH1 (C.thetaOnCurveH1 closed m)) = 0 := by
  have h : C.includeH1 (C.thetaOnCurveH1 closed m) ∈ LinearMap.range C.includeH1 :=
    ⟨C.thetaOnCurveH1 closed m, rfl⟩
  rw [C.include_project_exact] at h
  exact h

/-- Transfer the cocycle to a bounded realization of the joint residual
using its degree-one and degree-two coordinate identities. -/
theorem thetaHilbert_residual_eq_zero
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (residual : E →L[ℂ] Y)
    (oneCoordinates : E ≃ₗ[ℂ] (H × K) × M) (twoCoordinates : Y ≃ₗ[ℂ] F)
    (residual_formula : ∀ u, twoCoordinates (residual u) = C.residual (oneCoordinates u))
    {μ : M} (closed : D.doubleOne (C.beltramiHiggs μ) = 0) :
    residual (oneCoordinates.symm (C.beltramiHiggs μ, 0)) = 0 := by
  apply twoCoordinates.injective
  rw [map_zero, residual_formula, oneCoordinates.apply_symm_apply]
  exact C.thetaJoint_residual_eq_zero closed

end JointDeformation

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
