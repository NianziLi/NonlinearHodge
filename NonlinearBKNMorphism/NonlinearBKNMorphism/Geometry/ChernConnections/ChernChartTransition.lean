import NonlinearBKNMorphism.Geometry.ChernConnections.ChernUnitaryChart

/-! # The transformation of Chern coefficients in compatible unitary charts -/

noncomputable section
open Complex
namespace NonlinearHodge.PaperGeometry.ChernConnection

variable {L : Type*} [AddCommGroup L] [Module ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L]
variable {K : Submodule ℝ L} (direct : ∀ b : K, I • b.val ∈ K → b = 0)
variable (P : L →ₗ[ℂ] L) (pres : ∀ r : K, P r.val ∈ K)

/-- Holomorphic push-forward restricted to the compact real subspace. -/
def realPush : K →ₗ[ℝ] K :=
  (((P.restrictScalars ℝ).comp K.subtype)).codRestrict K pres

include pres in
private theorem span_preserved (z : ComplexSpan K) : P z.val ∈ ComplexSpan K := by
  obtain ⟨⟨a,b⟩, hab⟩ := z.property
  change a.val + I • b.val = z.val at hab
  refine ⟨(realPush P pres a, realPush P pres b), ?_⟩
  change P a.val + I • P b.val = P z.val
  simp [← hab]

/-- The same differential on the complexified coefficients. -/
def spanPush : ComplexSpan K →ₗ[ℝ] ComplexSpan K :=
  (((P.restrictScalars ℝ).comp (ComplexSpan K).subtype)).codRestrict _
    (span_preserved P pres)

theorem spanPush_split (a b : K) :
    spanPush P pres (split K direct (a,b)) =
      split K direct (realPush P pres a, realPush P pres b) := by
  apply Subtype.ext
  change P (a.val + I • b.val) = P a.val + I • P b.val
  simp

section Base
variable {B : Type*} [AddCommGroup B] [Module ℂ B] [Module ℝ B]
variable (g : B →ₗ[ℝ] K)

/-- The chart shift on a conjugate base vector, obtained from the real
derivative of the change of unitary trivializations. -/
def chartShift01 (b : B) : ComplexSpan K :=
  split K direct ((1/2 : ℝ) • g b, (1/2 : ℝ) • g (I • b))

def chartShift10 (b : B) : ComplexSpan K :=
  split K direct ((1/2 : ℝ) • g b, -((1/2 : ℝ) • g (I • b)))

theorem shift_conjugate (b : B) :
    conjugate K direct (chartShift01 direct g b) = chartShift10 direct g b :=
  conjugate_split K direct _ _

include pres in
/-- The affine (1,0) transition law follows from the (0,1) transition law.
The shift comes from a real K-valued differential, and the holomorphic
push-forward is only assumed to preserve K. -/
theorem chern_change_of_unitary_chart (b : B) {Ba Bb : ComplexSpan K}
    (change : Ba.val = P Bb.val + (chartShift01 direct g b).val) :
    (conjugate K direct Ba).val =
      P (conjugate K direct Bb).val + (chartShift10 direct g b).val := by
  have h : Ba = spanPush P pres Bb + chartShift01 direct g b := Subtype.ext change
  exact congrArg Subtype.val
    (chern_overlap direct (spanPush P pres) (realPush P pres)
      (spanPush_split direct P pres) h (shift_conjugate direct g b).symm)

end Base
end NonlinearHodge.PaperGeometry.ChernConnection
