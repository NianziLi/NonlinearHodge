import NonlinearBKNMorphism.Geometry.HarmonicMetric.DetVelocity
import NonlinearBKNMorphism.Geometry.HarmonicMetric.Curvature
import NonlinearBKNMorphism.Analysis.ChernLu.NormalLinear
import NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm

/-!
# The differential of the vertical divergence

A differentiable family of vertical vector fields has a canonical
complex-linear part of its vertical differential. The imaginary part
of the induced infinitesimal action on the determinant line gives
the imaginary divergence. This section computes its contribution
to the horizontal Levi form.
-/

noncomputable section
namespace NonlinearBKNMorphism.HarmonicMetric.VerticalDet

open Filter Subfibrations
open scoped ContDiff Topology

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ E]

set_option maxHeartbeats 750000
local instance divBaseDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance divFiberDim : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E

/-- Complex-linear part of the vertical block of the real Jacobian. -/
def verticalJet : (B × E →L[ℝ] E) →L[ℝ] (E →L[ℂ] E) := by
  let T : (B × E →L[ℝ] E) →ₗ[ℝ] (E →L[ℂ] E) :=
    { toFun := fun A => ChernLu.Normal.linearPart (A.comp (ContinuousLinearMap.inr ℝ B E))
      map_add' := by
        intro A D
        ext x
        change (2:ℂ)⁻¹ • (A (0,x) + D (0,x) - Complex.I •
            (A (0,Complex.I • x) + D (0,Complex.I • x))) =
          (2:ℂ)⁻¹ • (A (0,x) - Complex.I • A (0,Complex.I • x)) +
          (2:ℂ)⁻¹ • (D (0,x) - Complex.I • D (0,Complex.I • x))
        rw [smul_add Complex.I,← smul_add (2:ℂ)⁻¹]
        congr 1
        abel
      map_smul' := by
        intro r A
        ext x
        change (2:ℂ)⁻¹ • (r • A (0,x) - Complex.I • r • A (0,Complex.I • x)) =
          r • (2:ℂ)⁻¹ • (A (0,x) - Complex.I • A (0,Complex.I • x))
        rw [smul_comm Complex.I r,← smul_sub,smul_comm] }
  exact T.toContinuousLinearMap

theorem verticalJet_eq {A : B × E →L[ℝ] E} {K : E →L[ℂ] E}
    (h : ∀ z, A (0,z) = K z) : verticalJet A = K := by
  ext z
  change (2:ℂ)⁻¹ • (A (0,z) - Complex.I • A (0,Complex.I • z)) = K z
  rw [h,h,map_smul K,smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add,
    ← two_smul ℂ,inv_smul_smul₀ two_ne_zero]

def imaginaryDiv : (B × E →L[ℝ] E) →L[ℝ] ℝ :=
  Complex.imCLM.comp (((DetMetric.detD E).restrictScalars ℝ).comp verticalJet)

variable {F G : B × E → E} {y : B × E}

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ E] in
theorem vertical_read (d : DifferentiableAt ℝ F y)
    (h : DifferentiableAt ℂ (fun z => F (y.1,z)) y.2) (a : E) :
    fderiv ℝ F y (0,a) = fderiv ℂ (fun z => F (y.1,z)) y.2 a := by
  have j := (hasFDerivAt_const (𝕜 := ℝ) y.1 y.2).prodMk (hasFDerivAt_id y.2)
  have e := (d.hasFDerivAt.comp y.2 j).fderiv
  change fderiv ℝ (fun z => F (y.1,z)) y.2 = _ at e
  rw [h.fderiv_restrictScalars ℝ] at e
  exact (DFunLike.congr_fun e a).symm

theorem divergence_read (d : DifferentiableAt ℝ F y)
    (h : DifferentiableAt ℂ (fun z => F (y.1,z)) y.2) :
    imaginaryDiv (fderiv ℝ F y) =
      (DetMetric.detD E (fderiv ℂ (fun z => F (y.1,z)) y.2)).im :=
  congrArg (fun K => (DetMetric.detD E K).im) (verticalJet_eq (vertical_read d h))

/-- The directional derivative of one fiber coefficient along another
lifted field. -/
def along (v : B) (F G : B × E → E) (y : B × E) := fderiv ℝ G y (v,F y)

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ E] in
theorem curvature_along (H : FieldForm B E) (v w : B) :
    curvature H v w = along v (H v) (H w) - along w (H w) (H v) := by
  funext y
  have e (b : B) (a : E) (f : B × E → E) :
      fderiv ℝ f y (b,a) = fderiv ℝ f y (b,0) + fderiv ℝ f y (0,a) := by
    rw [← map_add]
    simp
  simp only [curvature,base,vbracket,act,along,Pi.add_apply,Pi.sub_apply,
    e v (H v y),e w (H w y)]
  abel

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ E] in
theorem along_deriv (hF : DifferentiableAt ℝ F y) (hG : ContDiffAt ℝ ∞ G y) (v : B) :
    HasFDerivAt (along v F G)
      ((fderiv ℝ G y).comp ((0 : B × E →L[ℝ] B).prod (fderiv ℝ F y)) +
        fderiv ℝ (fderiv ℝ G) y (v,F y)) y := by
  have d := ((hG.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have e := d.clm_apply ((hasFDerivAt_const (𝕜 := ℝ) v y).prodMk hF.hasFDerivAt)
  have h : (fderiv ℝ (fderiv ℝ G) y).flip (v,F y) = fderiv ℝ (fderiv ℝ G) y (v,F y) :=
    ContinuousLinearMap.ext fun b => hG.isSymmSndFDerivAt (by simp) b (v,F y)
  rw [h] at e
  exact e

theorem divergence_along (hF : ContDiffAt ℝ ∞ F y) (hG : ContDiffAt ℝ ∞ G y)
    (cF : DifferentiableAt ℂ (fun z => F (y.1,z)) y.2)
    (cG : DifferentiableAt ℂ (fun z => G (y.1,z)) y.2) (v : B) :
    imaginaryDiv (fderiv ℝ (along v F G) y) =
      (DetMetric.detD E ((verticalJet (fderiv ℝ G y)).comp
        (verticalJet (fderiv ℝ F y)))).im +
      imaginaryDiv (fderiv ℝ (fderiv ℝ G) y (v,F y)) := by
  have h := vertical_read (hF.differentiableAt (by simp)) cF
  have k := vertical_read (hG.differentiableAt (by simp)) cG
  rw [(along_deriv (hF.differentiableAt (by simp)) hG v).fderiv,map_add]
  refine congrArg (· + _) ?_
  apply congrArg (fun K => (DetMetric.detD E K).im)
  apply verticalJet_eq
  intro z
  change fderiv ℝ G y (0,fderiv ℝ F y (0,z)) = _
  rw [verticalJet_eq h,verticalJet_eq k,h,k]
  rfl

end NonlinearBKNMorphism.HarmonicMetric.VerticalDet
