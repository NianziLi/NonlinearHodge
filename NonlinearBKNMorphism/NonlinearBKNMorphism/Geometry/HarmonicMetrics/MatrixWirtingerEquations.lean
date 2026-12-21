import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuTraceDifferentiation
import NonlinearBKNMorphism.Geometry.HiggsBundles.PseudocurvatureCorrespondence
import Mathlib.Tactic.Module

noncomputable section
open Filter
open NzLean.ComplexGeometry.AssociatedBundle NzLean.DifferentialGeometry.Lemma232
open scoped Matrix Matrix.Norms.Frobenius Topology ContDiff

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Siu
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {E : Type*}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "i₀" => Complex.I
local notation "h₀" => (2:ℂ)⁻¹

local instance matHmatrixTopology : TopologicalSpace Mat :=
  (inferInstance : NormedAddCommGroup Mat).toUniformSpace.toTopologicalSpace
local instance matHmatrixCModule : Module ℂ Mat :=
  (inferInstance : NormedSpace ℂ Mat).toModule
local instance matHmatrixModule : Module ℝ Mat :=
  (inferInstance : NormedSpace ℝ Mat).toModule

theorem br_csmul (c : ℂ) (A B : Mat) : br (c • A) B = c • br A B := by
  rw [br,br,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem br_csmul' (c : ℂ) (A B : Mat) : br A (c • B) = c • br A B := by
  rw [br,br,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem half_c (A : Mat) : (1/2 : ℝ) • A = h₀ • A := by
  rw [← Complex.coe_smul]
  norm_num

theorem split_scale (p : Bool) (c : ℂ) (A B : Mat) :
    splitC p (c • A) (c • B) = c • splitC p A B := by
  cases p
  · change h₀ • (c • A + i₀ • c • B) = c • h₀ • (A + i₀ • B)
    rw [smul_comm i₀ c,← smul_add,smul_comm h₀ c]
  · change h₀ • (c • A - i₀ • c • B) = c • h₀ • (A - i₀ • B)
    rw [smul_comm i₀ c,← smul_sub,smul_comm h₀ c]

private theorem br_split (p : Bool) (A B C D : Mat) :
    br (coeff01 A B) (splitC p C D) =
      coeff01 (splitC p (br A C) (br A D)) (splitC p (br B C) (br B D)) := by
  rw [coeff01,br_csmul,br_add,br_csmul]
  cases p <;> simp only [splitC, Bool.false_eq_true, ite_false, ite_true, coeff10, coeff01,
    br_csmul',br_add',br_sub']

private theorem br_same (A B C D : Mat)
    (h : br A C - br B D = 0) (k : br A D + br B C = 0) (p : Bool) :
    br (splitC p A B) (splitC p C D) = 0 := by
  have h' := sub_eq_zero.mp h
  have k' := eq_neg_of_add_eq_zero_left k
  cases p <;>
    simp only [splitC, Bool.false_eq_true, ite_false, ite_true, coeff10, coeff01] <;>
    rw [br_csmul,br_csmul'] <;>
    simp only [br_csmul,br_csmul',br_add,br_add',br_sub,br_sub',h',k',smul_add,smul_sub,
      smul_neg,smul_smul i₀ i₀,Complex.I_mul_I,neg_one_smul] <;> abel

variable [NormedAddCommGroup E] [NormedSpace ℝ E] (J : E →L[ℝ] E)
    (B : E → E →L[ℝ] Matrix (Fin n) (Fin n) ℂ) (x : E)

def partAt (p : Bool) (u : E) : Mat := splitC p (B x u) (B x (J u))

/-- Derivative of a Wirtinger coefficient in an antiholomorphic direction. -/
def antiPartAt (p : Bool) (u v : E) : Mat :=
  coeff01 (splitC p (fderiv ℝ B x u v) (fderiv ℝ B x u (J v)))
    (splitC p (fderiv ℝ B x (J u) v) (fderiv ℝ B x (J u) (J v)))

private def F (u v : E) : Mat := fderiv ℝ B x u v + h₀ • br (B x u) (B x v)

private theorem F_split (p : Bool) (u v : E) :
    coeff01 (splitC p (F B x u v) (F B x u (J v)))
        (splitC p (F B x (J u) v) (F B x (J u) (J v))) =
      antiPartAt J B x p u v + h₀ • br (partAt J B x false u) (partAt J B x p v) := by
  unfold F partAt antiPartAt
  rw [splitC_add,splitC_add,split_scale,split_scale]
  change splitC false (_ + _) (_ + _) = _
  rw [splitC_add,split_scale]
  exact congrArg (fun z => antiPartAt J B x p u v + h₀ • z) (br_split p (B x u) (B x (J u))
    (B x v) (B x (J v))).symm

/-- The matrix Maurer–Cartan identity and Siu's symmetric covariant
derivative force the two principal Dolbeault equations. The remaining
two real commutator identities kill both pure bidegrees. -/
theorem split_equations (hJ : ∀ v, J (J v) = -v)
    (hMC : ∀ u v, fderiv ℝ B x u v - fderiv ℝ B x v u = -br (B x u) (B x v))
    (hT : ∀ u v, T J B x u v = 0)
    (hbr : ∀ u v, br (B x u) (B x v) - br (B x (J u)) (B x (J v)) = 0 ∧
      br (B x u) (B x (J v)) + br (B x (J u)) (B x v) = 0) :
    (∀ u v, antiPartAt J B x false u v - antiPartAt J B x false v u = 0) ∧
    (∀ u v, antiPartAt J B x true u v +
      h₀ • br (partAt J B x false u) (partAt J B x true v) = 0) ∧
    (∀ p u v, br (partAt J B x p u) (partAt J B x p v) = 0) := by
  have hs (u v : E) : F B x u v = F B x v u := by
    unfold F
    rw [br_flip (B x u) (B x v),sub_eq_iff_eq_add.mp (hMC u v)]
    module
  have ht (u v : E) : F B x u (J v) = F B x v (J u) := by
    have h := hT u v
    simp only [T,U,half_c,sub_eq_zero] at h
    exact h
  have h₁ (u v : E) : F B x (J u) v = F B x u (J v) := (hs _ _).trans (ht _ _)
  have h₂ (u v : E) : F B x (J u) (J v) = -F B x u v := by
    rw [ht,hJ,hs u v]
    simp only [F,map_neg,br_neg',smul_neg,neg_add]
  have hp (p : Bool) (u v : E) :
      br (partAt J B x p u) (partAt J B x p v) = 0 :=
    br_same _ _ _ _ (hbr u v).1 (hbr u v).2 p
  refine ⟨?_,?_,hp⟩
  · intro u v
    have he (a b : E) := F_split J B x false a b
    simp only [hp,smul_zero,add_zero] at he
    rw [← he,← he,h₂ u v,h₂ v u,h₁ u v,h₁ v u,hs u v,ht u v,sub_self]
  · intro u v
    rw [← F_split,h₁,h₂]
    change h₀ • (h₀ • (_ - i₀ • _) + i₀ • h₀ • (_ - i₀ • (-_))) = 0
    rw [smul_comm i₀ h₀,← smul_add]
    simp only [smul_neg,smul_sub,smul_smul i₀ i₀,Complex.I_mul_I,neg_one_smul]
    module

end ComplexFiberBundle.Geometry.HarmonicMetrics.Siu
end
