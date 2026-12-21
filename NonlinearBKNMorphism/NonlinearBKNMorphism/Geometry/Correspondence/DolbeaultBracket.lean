import NonlinearBKNMorphism.Geometry.DolbeaultOperators.DolbeaultInvolutivity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The bracket and the Nijenhuis tensor in real coordinates

A complexified field is represented by a pair of real vector fields.
Commuting the scalar derivatives yields the ordinary bracket pair.
For fields in the graph of J, its failure to lie in that graph is
precisely the negative Nijenhuis tensor.
-/

noncomputable section
open Filter VectorField NonlinearHodge.PaperGeometry.ComplexConnections
open scoped Topology ContDiff

namespace NonlinearBKNMorphism.Graphs.DolbeaultModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

/-- Unnormalized scalar action of the complex tangent vector a + i b. -/
def evaluate (f : E → ℂ) (x a b : E) : ℂ :=
  fderiv ℝ f x a + Complex.I * fderiv ℝ f x b

def act (a b : E → E) (f : E → ℂ) (x : E) := evaluate f x (a x) (b x)

variable {a b c d : E → E} {f : E → ℂ}

theorem act_diff (hf : ContDiffAt ℝ 2 f x) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) : DifferentiableAt ℝ (act a b f) x := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (hd.clm_apply ha).add ((hd.clm_apply hb).const_mul Complex.I)

private theorem act_deriv (hf : ContDiffAt ℝ 2 f x)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (v : E) :
    fderiv ℝ (act a b f) x v =
      (fderiv ℝ f x (fderiv ℝ a x v) + fderiv ℝ (fderiv ℝ f) x v (a x)) +
      Complex.I * (fderiv ℝ f x (fderiv ℝ b x v) + fderiv ℝ (fderiv ℝ f) x v (b x)) := by
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  exact DFunLike.congr_fun ((hd.clm_apply ha.hasFDerivAt).add
    ((hd.clm_apply hb.hasFDerivAt).const_mul Complex.I)).fderiv v

set_option maxHeartbeats 1000000 in
theorem act_commutator (hf : ContDiffAt ℝ 2 f x)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x) :
    evaluate (act c d f) x (a x) (b x) - evaluate (act a b f) x (c x) (d x) =
      evaluate f x (bracketPair a b c d x).1 (bracketPair a b c d x).2 := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  unfold evaluate
  rw [act_deriv hf hc hd,act_deriv hf hc hd,act_deriv hf ha hb,act_deriv hf ha hb,
    hs.eq (c x) (a x),hs.eq (c x) (b x),hs.eq (d x) (a x),hs.eq (d x) (b x)]
  simp only [bracketPair,lieBracket,map_add,map_sub,mul_add,← mul_assoc,Complex.I_mul_I]
  ring

/-- Characterization of the antiholomorphic graph using J² = -1. -/
theorem graph_iff {J : E →L[ℝ] E} (hs : ∀ v, J (J v) = -v) (r t : E) :
    t = J r ↔ r + J t = 0 := by
  constructor
  · rintro rfl
    rw [hs,add_neg_cancel]
  · intro h
    have e := congrArg J h
    rw [map_add,hs,map_zero,← sub_eq_add_neg] at e
    exact (sub_eq_zero.mp e).symm

set_option maxHeartbeats 1200000 in
theorem bracket_defect {J : E → E →L[ℝ] E}
    (hJ : DifferentiableAt ℝ J x) (hs : ∀ v, J x (J x v) = -v)
    (ha : DifferentiableAt ℝ a x) (hc : DifferentiableAt ℝ c x)
    (hb : b =ᶠ[𝓝 x] fun y => J y (a y)) (hd : d =ᶠ[𝓝 x] fun y => J y (c y)) :
    (bracketPair a b c d x).1 + J x (bracketPair a b c d x).2 =
      -(fderiv ℝ J x (J x (a x)) (c x) - fderiv ℝ J x (J x (c x)) (a x) +
        J x (fderiv ℝ J x (c x) (a x) - fderiv ℝ J x (a x) (c x))) := by
  simp only [bracketPair,lieBracket,hb.fderiv_eq (𝕜 := ℝ),hd.fderiv_eq (𝕜 := ℝ),
    hb.eq_of_nhds,hd.eq_of_nhds,fderiv_clm_apply hJ ha,fderiv_clm_apply hJ hc,
    add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,map_add,map_sub,hs]
  abel

end NonlinearBKNMorphism.Graphs.DolbeaultModel
