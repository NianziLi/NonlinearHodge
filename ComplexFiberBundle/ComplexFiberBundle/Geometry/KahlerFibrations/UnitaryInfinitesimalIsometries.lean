import ComplexFiberBundle.Geometry.KahlerFibrations.UnitaryProduct
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Infinitesimal isometries in unitary product coordinates -/

noncomputable section
open Filter VectorField
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.UnitaryProduct

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The infinitesimal field of a smooth family of fiber maps through the
identity. Only a germ of the family is used at each fiber point. -/
def velocity (F : ℝ × V → V) (y : V) : V :=
  fderiv ℝ F (0,y) (1,0)

private theorem derivativesOfFamily
    (F : ℝ × V → V) (z : V) (hF : ContDiffAt ℝ 2 F (0,z))
    (identity : (fun y => F (0,y)) =ᶠ[𝓝 z] id) :
    F (0,z) = z ∧
    HasDerivAt (fun t : ℝ => F (t,z)) (velocity F z) 0 ∧
    (∀ u : V, fderiv ℝ F (0,z) (0,u) = u) ∧
    ∀ u : V, HasDerivAt (fun t : ℝ => fderiv ℝ F (t,z) (0,u))
      (fderiv ℝ (velocity F) z u) 0 := by
  let a : ℝ × V := (0,z)
  let J := fderiv ℝ F
  let L := fderiv ℝ J a
  have dF : DifferentiableAt ℝ F a := hF.differentiableAt (by norm_num)
  have hJ : DifferentiableAt ℝ J a :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let iv := ContinuousLinearMap.inr ℝ ℝ V
  let it := ContinuousLinearMap.inl ℝ ℝ V
  have dv : HasFDerivAt (fun y : V => (0,y)) iv z := hasFDerivAt_prodMk_right 0 z
  have dt : HasFDerivAt (fun t : ℝ => (t,z)) it 0 := hasFDerivAt_prodMk_left 0 z
  refine ⟨identity.eq_of_nhds,(dF.hasFDerivAt.comp 0 dt).hasDerivAt,?_,?_⟩
  · intro u
    have eq := (dF.hasFDerivAt.comp z dv).fderiv
    change fderiv ℝ (fun y : V => F (0,y)) z = (J a).comp iv at eq
    rw [identity.fderiv_eq,fderiv_id] at eq
    exact (congrArg (fun M : V →L[ℝ] V => M u) eq).symm
  · intro u
    have dA : fderiv ℝ (velocity F) z u = L (0,u) (1,0) := by
      have h := ((hJ.hasFDerivAt.comp z dv).clm_apply
        (hasFDerivAt_const ((1 : ℝ),(0 : V)) z)).fderiv
      simpa only [velocity,Function.comp_apply,ContinuousLinearMap.add_apply,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.zero_apply,map_zero,zero_add,
        ContinuousLinearMap.flip_apply,iv,ContinuousLinearMap.inr_apply] using!
          congrArg (fun M : V →L[ℝ] V => M u) h
    have sym : L (1,0) (0,u) = L (0,u) (1,0) :=
      (hF.isSymmSndFDerivAt (by simp)).eq _ _
    rw [dA,← sym]
    let ev : ((ℝ × V) →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V (0,u)
    have dJ : HasFDerivAt (J ∘ fun t : ℝ => (t,z)) (L.comp it) 0 := hJ.hasFDerivAt.comp 0 dt
    exact (ev.hasFDerivAt.comp 0 dJ).hasDerivAt

private theorem derivative_evaluation
    (form : V → V →L[ℝ] V →L[ℝ] ℝ) (z v w : V)
    (hform : DifferentiableAt ℝ form z)
    {q a b : ℝ → V} {dq da db : V}
    (origin : q 0 = z) (av : a 0 = v) (bw : b 0 = w)
    (hq : HasDerivAt q dq 0) (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0) :
    HasDerivAt (fun t => form (q t) (a t) (b t))
      (fderiv ℝ form z dq v w + form z da w + form z v db) 0 := by
  have h : HasFDerivAt form (fderiv ℝ form z) (q 0) := by
    rw [origin]
    exact DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (f := form) (x := z) hform
  have h₁ : HasDerivAt (fun t => form (q t)) (fderiv ℝ form z dq) 0 :=
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (l := form) 0 h hq
  have h₂ : HasDerivAt (fun t => form (q t) (a t))
      (fderiv ℝ form z dq v + form z da) 0 := by
    simpa only [origin,av] using h₁.clm_apply ha
  simpa only [origin,av,bw,ContinuousLinearMap.add_apply] using h₂.clm_apply hb

/-- Differentiating pullback invariance of the model form along a smooth
family through the identity proves the Lie-derivative hypothesis in the
Chern connection construction. A one-parameter subgroup law is unnecessary. -/
theorem lieDerivative_velocity_eq_zero
    (form : V → V →L[ℝ] V →L[ℝ] ℝ) (F : ℝ × V → V) (z v w : V)
    (hform : DifferentiableAt ℝ form z) (hF : ContDiffAt ℝ 2 F (0,z))
    (identity : (fun y => F (0,y)) =ᶠ[𝓝 z] id)
    (preserves : (fun t : ℝ => form (F (t,z))
      (fderiv ℝ F (t,z) (0,v)) (fderiv ℝ F (t,z) (0,w))) =ᶠ[𝓝 0] fun _ => form z v w) :
    lieDerivative form (velocity F) z v w = 0 := by
  obtain ⟨eq,hq,hv,h⟩ := derivativesOfFamily F z hF identity
  let q (t : ℝ) := F (t,z)
  let a (t : ℝ) := fderiv ℝ F (t,z) (0,v)
  let b (t : ℝ) := fderiv ℝ F (t,z) (0,w)
  have jet := derivative_evaluation form z v w hform (q := q) (a := a) (b := b)
    eq (hv v) (hv w) hq (h v) (h w)
  have de := jet.deriv
  have zero : deriv (fun _ : ℝ => form z v w) 0 = 0 := by simp
  have sumZero := de.symm.trans (preserves.deriv_eq.trans zero)
  have hd : HasFDerivAt form (fderiv ℝ form z) z :=
    DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (f := form) (x := z) hform
  have dv : HasFDerivAt (fun y => form y v)
      ((ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) v).comp (fderiv ℝ form z)) z := by
    convert hd.clm_apply (hasFDerivAt_const v z) using 1
    ext m w
    simp
  have dw : HasFDerivAt (fun y => form y v w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp
        ((ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) v).comp (fderiv ℝ form z))) z := by
    convert dv.clm_apply (hasFDerivAt_const w z) using 1
    ext m
    simp
  have der := dw.fderiv
  unfold lieDerivative lieBracket
  rw [der]
  change fderiv ℝ form z (velocity F z) v w -
    form z (fderiv ℝ (fun _ => v) z (velocity F z) - fderiv ℝ (velocity F) z v) w -
    form z v (fderiv ℝ (fun _ => w) z (velocity F z) - fderiv ℝ (velocity F) z w) = 0
  simp only [fderiv_const_apply,zero_apply,zero_sub,map_neg,
    neg_apply,sub_neg_eq_add]
  exact sumZero

end NonlinearHodge.PaperGeometry.UnitaryProduct
