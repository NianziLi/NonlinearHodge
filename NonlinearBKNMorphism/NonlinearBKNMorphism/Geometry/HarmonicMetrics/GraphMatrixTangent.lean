import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AlgebraicLineDuality

noncomputable section
open NormedSpace Module LinearMap MulOpposite
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.HarmonicMetrics.ExpTwist
open ComplexFiberBundle.Geometry.HarmonicMetrics.MatrixAtlas
open scoped ContDiff

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.AlgebraicTangents

set_option maxHeartbeats 2400000

variable {R : ReductiveGroup}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable (T : R.Points →* Module.End ℂ V)

def graph : R.Points →* (R.A × Operator V) :=
  R.rep.prod (forgetNorm.symm.toMonoidHom.comp T)

def joint {R : ReductiveGroup} : Operator (vector R.n) × Operator V →ₗ[ℂ] R.A × Operator V where
  toFun p := ((p.1,op (-p.1)),p.2)
  map_add' p q := by simp [add_comm]
  map_smul' a p := by simp

def lie : Submodule ℂ (Operator (vector R.n) × Operator V) :=
  (matrixTangent (graph T)).comap (joint (R := R))

open private poly_diff from NonlinearBKNMorphism.Geometry.HarmonicMetrics.TranslatedComplexAtlas

theorem graph_closed (ht : Regular T) : HolomorphicallyClosed (graph T) := by
  intro a h
  let F : R.A × Operator V →L[ℂ] R.A := ContinuousLinearMap.fst ℂ _ _
  let G : R.A × Operator V →L[ℂ] Operator V := ContinuousLinearMap.snd ℂ _ _
  have m : a.1 ∈ Set.range R.rep := by
    apply R.rep_closed
    intro f hf hf0
    exact h (f ∘ F) (hf.comp F.differentiable) hf0
  obtain ⟨g,hg⟩ := m
  refine ⟨g,Prod.ext hg ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  rw [map_sub]
  obtain ⟨P,hP⟩ := ht l v
  let L := LinearMap.toContinuousLinearMap l
  let f : R.A × Operator V → ℂ :=
    fun x => MvPolynomial.eval (R.coords x.1) P - L (x.2 v)
  have df : Differentiable ℂ f :=
    ((poly_diff R P).comp F.differentiable).sub
      (L.differentiable.comp (G.differentiable.clm_apply (differentiable_const v)))
  have hf (k : R.Points) : f (graph T k) = 0 := by
    change MvPolynomial.eval (R.coords (R.rep k)) P - l (T k v) = 0
    rw [R.coords_rep,hP,sub_self]
  have hz := h f df hf
  change MvPolynomial.eval (R.coords a.1) P - l (a.2 v) = 0 at hz
  rw [← hg,R.coords_rep,hP] at hz
  exact hz

private lemma prod_exp {A B : Type*} [NormedRing A] [NormedRing B]
    [NormedAlgebra ℂ A] [NormedAlgebra ℂ B] [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    (a : A) (b : B) :
    exp (a,b) = (exp a, exp b) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : CompleteSpace A := FiniteDimensional.completeSpace ℂ _
  let _ : CompleteSpace B := FiniteDimensional.completeSpace ℂ _
  exact Prod.ext (Prod.fst_exp _) (Prod.snd_exp _)

theorem joint_exp {R : ReductiveGroup} (X : Operator (vector R.n)) (D : Operator V) (t : ℂ) :
    exp (t • joint (R := R) (X,D)) =
      ((exp (t • X),op (exp ((-t) • X))),exp (t • D)) := by
  change exp ((t • X, op (t • (-X))), t • D) = _
  rw [prod_exp,prod_exp,smul_neg,neg_smul,exp_op]

theorem lie_iff (ht : Regular T) (X : Operator (vector R.n)) (D : Operator V) :
    (X,D) ∈ lie T ↔ Exponentiates T X D := by
  have e (t : ℂ) (g : R.Points) :
      graph T g = exp (t • joint (R := R) (X,D)) ↔
        line X t = g.val ∧ exp (t • D) = forgetNorm.symm (T g) := by
    rw [joint_exp]
    constructor
    · intro h
      exact ⟨Units.ext (congrArg (fun a : R.A × Operator V => a.1.1.toLinearMap) h).symm,
        (congrArg Prod.snd h).symm⟩
    · rintro ⟨h,h'⟩
      refine Prod.ext (Prod.ext ?_ ?_) h'.symm
      · exact congrArg (fun u : LinearUnits R.n => forgetNorm.symm u.val) h.symm
      · exact congrArg (fun u : LinearUnits R.n => op (forgetNorm.symm (u⁻¹).val)) h.symm
  constructor
  · intro h t
    obtain ⟨g,hg⟩ := exp_mem (graph T) (graph_closed T ht)
      ((matrixTangent (graph T)).smul_mem t (show joint (R := R) (X,D) ∈ _ from h))
    exact ⟨g,(e t g).mp hg⟩
  · intro h f hf hf0
    let Z := joint (R := R) (X,D)
    have h0 : (fun t : ℂ => f (exp (t • Z))) = fun _ => 0 := by
      funext t
      obtain ⟨g,hg⟩ := h t
      rw [show exp (t • Z) = graph T g from ((e t g).mpr hg).symm,hf0]
    let _ : CompleteSpace (R.A × Operator V) := FiniteDimensional.completeSpace ℂ _
    have hd := ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt 0
      (hasDerivAt_exp_smul_const Z (0 : ℂ))
    simp only [Function.comp_def] at hd
    have ez : (0 : ℂ) • Z = 0 := zero_smul ℂ Z
    rw [h0,ez,exp_zero,one_mul] at hd
    exact hd.unique (hasDerivAt_const _ _)

end ComplexFiberBundle.Geometry.HarmonicMetrics.AlgebraicTangents
end
