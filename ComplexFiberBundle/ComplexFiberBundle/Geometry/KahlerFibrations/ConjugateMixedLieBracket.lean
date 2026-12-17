import Mathlib.Tactic.Abel
import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleGMBracket

noncomputable section

open scoped Manifold ContDiff
open NonlinearHodge NonlinearHodge.PaperGeometry
open VectorField

namespace NzLean.RelativelyKahlerFibrations.ConjugateMixedLieBracket

attribute [local instance] Submersion.underlyingRealManifold

private abbrev realModel (X : ComplexManifold) := 𝓘(ℝ, X.model)

variable (X : ComplexManifold) (U : Set X.carrier)

abbrev RealFieldOn := (x : U) → TangentSpace (realModel X) x.val

/-- The two real tangent components of a complexified vector field on U. -/
abbrev ComplexFieldOn := RealFieldOn X U × RealFieldOn X U

abbrev ComplexTangentValue (x : X.carrier) :=
  TangentSpace (realModel X) x × TangentSpace (realModel X) x

/-- Extend by zero to evaluate the ambient manifold bracket at interior points. -/
def extendLocal (a : RealFieldOn X U) (x : X.carrier) : TangentSpace (realModel X) x := by
  classical
  exact if hx : x ∈ U then a ⟨x, hx⟩ else 0

private lemma extendLocal_neg_one (a : RealFieldOn X U) :
    extendLocal X U ((-1 : ℝ) • a) = (-1 : ℝ) • extendLocal X U a := by
  classical
  funext x
  by_cases hx : x ∈ U <;> simp [extendLocal, hx]

def SmoothRealOn (a : RealFieldOn X U) : Prop :=
  ContMDiffOn (realModel X) (realModel X).tangent ∞
    (fun y => (extendLocal X U a y : TangentBundle (realModel X) X.carrier)) U

/-- In real and imaginary components, the +i eigenspace has imaginary part −J times the real part. -/
def SmoothTenField (A : ComplexFieldOn X U) : Prop :=
  (∀ x : U, (show X.model from A.2 x) = -(Complex.I • (show X.model from A.1 x))) ∧
    SmoothRealOn X U A.1 ∧ SmoothRealOn X U A.2

def conjugateField (A : ComplexFieldOn X U) : ComplexFieldOn X U :=
  (A.1, (-1 : ℝ) • A.2)

def conjugateValue {x : X.carrier} (z : ComplexTangentValue X x) :
    ComplexTangentValue X x := (z.1, -z.2)

/-- The commutator of the complexified actions, expanded in real and imaginary parts using the real manifold Lie bracket. -/
def complexBracket (A B : ComplexFieldOn X U) (x : U) : ComplexTangentValue X x.val :=
  (mlieBracket (realModel X) (extendLocal X U A.1) (extendLocal X U B.1) x.val -
    mlieBracket (realModel X) (extendLocal X U A.2) (extendLocal X U B.2) x.val,
   mlieBracket (realModel X) (extendLocal X U A.1) (extendLocal X U B.2) x.val +
    mlieBracket (realModel X) (extendLocal X U A.2) (extendLocal X U B.1) x.val)

/-- Li–Sheng, *Relatively Kähler fibrations*, Example 4.16, around line 1650.
The two brackets in the paper's commutator calculation have equal real parts
and opposite imaginary parts. The vanishing implication applies to the
vertical and horizontal fields of the adapted frame in the example. -/
lemma conjugate_mixed_lie_bracket (hU : IsOpen U) (A B : ComplexFieldOn X U)
    (hA : SmoothTenField X U A) (hB : SmoothTenField X U B) :
    complexBracket X U (conjugateField X U A) B =
        (fun x => conjugateValue X (complexBracket X U A (conjugateField X U B) x)) ∧
      ((∀ x : U, complexBracket X U A (conjugateField X U B) x = 0) →
        ∀ x : U, complexBracket X U (conjugateField X U A) B x = 0) := by
  letI : CompleteSpace X.model := FiniteDimensional.completeSpace ℂ X.model
  have differentiableAt (a : RealFieldOn X U) (ha : SmoothRealOn X U a) (x : U) :
      MDifferentiableAt (realModel X) (realModel X).tangent
        (fun y => (extendLocal X U a y : TangentBundle (realModel X) X.carrier)) x.val := by
    unfold SmoothRealOn at ha
    exact ((ha x.val x.property).contMDiffAt (hU.mem_nhds x.property)).mdifferentiableAt (by simp)
  have heq : complexBracket X U (conjugateField X U A) B =
      (fun x => conjugateValue X (complexBracket X U A (conjugateField X U B) x)) := by
    funext x
    have negLeft (b : RealFieldOn X U) :
        mlieBracket (realModel X) (extendLocal X U ((-1 : ℝ) • A.2))
            (extendLocal X U b) x.val =
          -mlieBracket (realModel X) (extendLocal X U A.2) (extendLocal X U b) x.val := by
      rw [extendLocal_neg_one]
      erw [VectorField.mlieBracket_const_smul_left (differentiableAt A.2 hA.2.2 x)] <;>
        exact neg_one_smul _ _
    have negRight (a : RealFieldOn X U) :
        mlieBracket (realModel X) (extendLocal X U a)
            (extendLocal X U ((-1 : ℝ) • B.2)) x.val =
          -mlieBracket (realModel X) (extendLocal X U a) (extendLocal X U B.2) x.val := by
      rw [extendLocal_neg_one]
      erw [VectorField.mlieBracket_const_smul_right (differentiableAt B.2 hB.2.2 x)] <;>
        exact neg_one_smul _ _
    simp only [complexBracket, conjugateField, conjugateValue, negLeft, negRight]
    exact Prod.ext rfl (by abel)
  refine ⟨heq, ?_⟩
  intro hz x
  have hx := congrArg (fun F : (y : U) → ComplexTangentValue X y.val => F x) heq
  change complexBracket X U (conjugateField X U A) B x =
    conjugateValue X (complexBracket X U A (conjugateField X U B) x) at hx
  rw [hx, hz x]
  exact Prod.ext rfl (neg_zero : -(0 : TangentSpace (realModel X) x.val) = 0)

end NzLean.RelativelyKahlerFibrations.ConjugateMixedLieBracket

end
