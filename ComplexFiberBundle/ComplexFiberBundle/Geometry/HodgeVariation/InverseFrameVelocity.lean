import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {g : ℂ → L ≃ₗ[ℂ] L} {z : ℂ} {g₁ g₂ : L}

open private barred_iff directional_values from ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange

private abbrev Vec (L : Type*) [LieRing L] [LieAlgebra ℂ L] :=
  Fin (Module.finrank ℂ L) → ℂ

private def coordIso (L : Type*) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] :
    L ≃ₗ[ℂ] Vec L := (Module.finBasis ℂ L).equivFun

private theorem coords_at {f : ℂ → L} {u v : L} :
    (DzAt f z u ∧ DbarAt f z v) ↔
      DifferentiableAt ℝ (coordIso L ∘ f) z ∧
      fderiv ℝ (coordIso L ∘ f) z 1 = coordIso L (u + v) ∧
      fderiv ℝ (coordIso L ∘ f) z Complex.I = coordIso L (Complex.I • (u - v)) := by
  let e := coordIso L
  let a := fun k => (LinearMap.proj k).comp e.toLinearMap
  constructor
  · rintro ⟨hu,hv⟩
    have hd : DifferentiableAt ℝ (e ∘ f) z := by
      apply differentiableAt_pi.mpr
      intro k
      obtain ⟨_,hd,_⟩ := hv (a k)
      exact hd.differentiableAt
    have h (k) (d : ℂ) :
        fderiv ℝ (e ∘ f) z d k = fderiv ℝ (fun w => a k (f w)) z d := by
      have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℂ L) => ℂ)
        k).hasFDerivAt.comp z hd.hasFDerivAt
      exact (DFunLike.congr_fun hp.fderiv d).symm
    refine ⟨hd,?_,?_⟩
    · funext k
      exact (h k 1).trans ((directional_values (hv (a k)) (hu (a k))).1.trans
        (map_add (a k) u v).symm)
    · funext k
      rw [h k Complex.I,(directional_values (hv (a k)) (hu (a k))).2]
      change _ = a k (Complex.I • (u-v))
      rw [map_smul,map_sub]
      rfl
  · rintro ⟨hd,h₁,h₂⟩
    have hh (l : L →ₗ[ℂ] ℂ) : ScalarBar (fun w => conj (l (f w))) z (conj (l u)) ∧
        ScalarBar (fun w => l (f w)) z (l v) := by
      let r := (l.comp e.symm.toLinearMap).toContinuousLinearMap.restrictScalars ℝ
      have hr (w) : r (e w) = l w := by
        change l (e.symm (e w)) = _
        rw [e.symm_apply_apply]
      have ht : HasFDerivAt (fun w => l (f w)) (r.comp (fderiv ℝ (e ∘ f) z)) z := by
        refine (r.hasFDerivAt.comp z hd.hasFDerivAt).congr_of_eventuallyEq ?_
        exact Eventually.of_forall fun w => (hr (f w)).symm
      refine ⟨(barred_iff ht).mpr ?_,_,ht,?_⟩
      all_goals
        simp only [ContinuousLinearMap.comp_apply]
        rw [h₁,h₂,hr,hr,map_add,map_smul,map_sub,smul_eq_mul]
        ring
    exact ⟨fun l => (hh l).1,fun l => (hh l).2⟩

private def frame (A : L ≃ₗ[ℂ] L) : Vec L →L[ℂ] Vec L :=
  ((coordIso L).symm.trans (A.trans (coordIso L))).toLinearMap.toContinuousLinearMap

private theorem frame_eval (A : L ≃ₗ[ℂ] L) (x : L) :
    frame A (coordIso L x) = coordIso L (A x) := by
  change coordIso L (A ((coordIso L).symm (coordIso L x))) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem frame_inverse (A : L ≃ₗ[ℂ] L) : IsUnit (frame A) ∧
    Ring.inverse (frame A) = frame A.symm := by
  let U : (Vec L →L[ℂ] Vec L)ˣ := {
    val := frame A
    inv := frame A.symm
    val_inv := by
      ext v
      obtain ⟨x,rfl⟩ := (coordIso L).surjective v
      rw [mul_apply_eq_comp,frame_eval,frame_eval,LinearEquiv.apply_symm_apply]
      rfl
    inv_val := by
      ext v
      obtain ⟨x,rfl⟩ := (coordIso L).surjective v
      rw [mul_apply_eq_comp,frame_eval,frame_eval,LinearEquiv.symm_apply_apply]
      rfl }
  exact ⟨U.isUnit,Ring.inverse_unit U⟩

private theorem frame_diff (h : ∀ v, DifferentiableAt ℝ
    (fun t => coordIso L (g t v)) z) :
    DifferentiableAt ℝ (fun t => frame (g t)) z := by
  let e := Module.finBasis ℂ L
  let l := fun k => ((e.coord k).comp (coordIso L).symm.toLinearMap).toContinuousLinearMap
  let T := fun k => ContinuousLinearMap.smulRightL ℂ (Vec L) (Vec L) (l k)
  have he : (fun t => frame (g t)) =
      fun t => ∑ k, T k (coordIso L (g t (e k))) := by
    funext t
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := (coordIso L).surjective v
    rw [frame_eval,sum_apply]
    have hl (k) : l k (coordIso L x) = e.coord k x := by
      change e.coord k ((coordIso L).symm (coordIso L x)) = _
      rw [LinearEquiv.symm_apply_apply]
    change _ = ∑ k, l k (coordIso L x) • coordIso L (g t (e k))
    simp_rw [hl]
    simpa only [map_sum,map_smul] using!
      congrArg (fun u => coordIso L (g t u)) (e.sum_repr x).symm
  rw [he]
  apply DifferentiableAt.fun_sum
  intro k _
  exact ((T k).restrictScalars ℝ).differentiableAt.comp z (h (e k))

private theorem frame_diff_inv (h : ∀ v, DifferentiableAt ℝ
    (fun t => coordIso L (g t v)) z) :
    DifferentiableAt ℝ (fun t => frame (g t).symm) z := by
  exact ((frame_diff h).inverse (frame_inverse (g z)).1).congr_of_eventuallyEq
    (Eventually.of_forall fun w => (frame_inverse (g w)).2.symm)

private theorem column_product {f : ℂ → L}
    (hg : ∀ v, DifferentiableAt ℝ (fun t => coordIso L (g t v)) z)
    (hf : DifferentiableAt ℝ (coordIso L ∘ f) z) :
    DifferentiableAt ℝ (fun t => coordIso L (g t (f t))) z ∧
      ∀ d, fderiv ℝ (fun t => coordIso L (g t (f t))) z d =
        frame (g z) (fderiv ℝ (coordIso L ∘ f) z d) +
          fderiv ℝ (fun t => coordIso L (g t (f z))) z d := by
  let M := fun t => (frame (g t)).restrictScalars ℝ
  have hM : DifferentiableAt ℝ M z :=
    (ContinuousLinearMap.restrictScalarsL ℂ (Vec L) (Vec L) ℝ ℝ).differentiableAt.comp z
      (frame_diff hg)
  have he (v : ℂ → L) : (fun t => coordIso L (g t (v t))) =
      fun t => M t (coordIso L (v t)) := funext fun t => (frame_eval _ _).symm
  rw [he f,he (fun _ => f z)]
  have hd := hM.hasFDerivAt.clm_apply hf.hasFDerivAt
  refine ⟨hd.differentiableAt,fun d => ?_⟩
  erw [hd.fderiv,(hM.hasFDerivAt.clm_apply (hasFDerivAt_const (coordIso L (f z)) z)).fderiv]
  change M z (fderiv ℝ (coordIso L ∘ f) z d) + fderiv ℝ M z d (coordIso L (f z)) =
    M z (fderiv ℝ (coordIso L ∘ f) z d) + (M z 0 + fderiv ℝ M z d (coordIso L (f z)))
  rw [map_zero,zero_add]

/-- Leibniz rule for a moving frame with prescribed column velocities.
The two velocities need only be specified pointwise on vectors. -/
theorem frame_velocity_apply {a b : L → L}
    (hg : ∀ x, DzAt (fun w => g w x) z (a x) ∧ DbarAt (fun w => g w x) z (b x))
    {f : ℂ → L} {u v : L} (hf : DzAt f z u ∧ DbarAt f z v) :
    DzAt (fun w => g w (f w)) z (a (f z) + g z u) ∧
      DbarAt (fun w => g w (f w)) z (b (f z) + g z v) := by
  have hc (x) := coords_at.mp (hg x)
  obtain ⟨hd,he₁,he₂⟩ := coords_at.mp hf
  obtain ⟨h,h'⟩ := column_product (g := g) (fun x => (hc x).1) hd
  apply coords_at.mpr
  refine ⟨h,?_,?_⟩
  · erw [h' 1,he₁,(hc (f z)).2.1,frame_eval,← map_add,map_add (g z)]
    congr 1
    abel
  · erw [h' Complex.I,he₂,(hc (f z)).2.2,frame_eval,← map_add,map_smul (g z),
      map_sub (g z),← smul_add]
    congr 2
    abel

/-- Derivative of the columns of the inverse frame. No derivative
assumption on the inverse is needed. -/
theorem inverse_frame_velocity
    (hg : ∀ x, DzAt (fun w => g w x) z ⁅g₁,g z x⁆ ∧
      DbarAt (fun w => g w x) z ⁅g₂,g z x⁆) (x : L) :
    DzAt (fun w => (g w).symm x) z (-(g z).symm ⁅g₁,x⁆) ∧
      DbarAt (fun w => (g w).symm x) z (-(g z).symm ⁅g₂,x⁆) := by
  let f := fun w => (g w).symm x
  have hc (v) := coords_at.mp (hg v)
  let M := fun t => (frame (g t).symm).restrictScalars ℝ
  have hM : DifferentiableAt ℝ M z :=
    (ContinuousLinearMap.restrictScalarsL ℂ (Vec L) (Vec L) ℝ ℝ).differentiableAt.comp z
      (frame_diff_inv (g := g) (fun v => (hc v).1))
  have hd : DifferentiableAt ℝ (coordIso L ∘ f) z :=
    (hM.clm_apply (differentiableAt_const (coordIso L x))).congr_of_eventuallyEq
      (Eventually.of_forall fun w => (frame_eval (g w).symm x).symm)
  obtain ⟨_,he⟩ := column_product (g := g) (fun v => (hc v).1) hd
  have heq : (fun t => coordIso L (g t (f t))) = (fun _ => coordIso L x) := by
    funext t
    rw [show g t (f t) = x from (g t).apply_symm_apply _]
  rw [heq,fderiv_fun_const] at he
  have hinj : Function.Injective (frame (g z)) := by
    intro v w h
    obtain ⟨u,rfl⟩ := (coordIso L).surjective v
    obtain ⟨v,rfl⟩ := (coordIso L).surjective w
    rw [frame_eval,frame_eval] at h
    exact congrArg (coordIso L) ((g z).injective ((coordIso L).injective h))
  apply coords_at.mpr
  refine ⟨hd,hinj ?_,hinj ?_⟩
  · refine (eq_neg_of_add_eq_zero_left (he 1).symm).trans ?_
    refine (congrArg Neg.neg (hc (f z)).2.1).trans ?_
    rw [frame_eval]
    simp only [f,map_add,map_neg,LinearEquiv.apply_symm_apply]
    abel
  · refine (eq_neg_of_add_eq_zero_left (he Complex.I).symm).trans ?_
    refine (congrArg Neg.neg (hc (f z)).2.2).trans ?_
    rw [frame_eval]
    simp only [f,map_smul,map_sub,map_neg,LinearEquiv.apply_symm_apply,smul_neg,smul_sub]
    abel

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
