import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GraphMatrixTangent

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
abbrev Pair (R : ReductiveGroup) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  Operator (vector R.n) × Operator V

def eval : R.Points →* Pair R V where
  toFun g := ((R.rep g).1, (graph T g).2)
  map_one' := by simp
  map_mul' g h := by simp

open private prod_exp from NonlinearBKNMorphism.Geometry.HarmonicMetrics.GraphMatrixTangent

theorem lie_iff_pair (ht : Regular T) (Z : Pair R V) :
    Z ∈ lie T ↔ ∀ t : ℂ, exp (t • Z) ∈ Set.range (eval T) := by
  change (Z.1,Z.2) ∈ lie T ↔ _
  rw [lie_iff T ht]
  unfold Exponentiates
  apply forall_congr'
  intro t
  change _ ↔ ∃ g, eval T g = exp (t • Z)
  apply exists_congr
  intro g
  change (_ ∧ _) ↔ eval T g = exp (t • Z.1,t • Z.2)
  rw [prod_exp]
  constructor
  · rintro ⟨h,h'⟩
    exact Prod.ext (congrArg (fun u : LinearUnits R.n => forgetNorm.symm u.val) h.symm)
      h'.symm
  · intro h
    exact ⟨Units.ext (congrArg (fun a : Pair R V => a.1.toLinearMap) h).symm,
      (congrArg Prod.snd h).symm⟩

theorem project_velocity (ht : Regular T) (Z : matrixTangent (graph T)) :
    (Z.val.1.1,Z.val.2) ∈ lie T := by
  rw [lie_iff_pair T ht]
  intro t
  obtain ⟨g,hg⟩ := exp_mem (graph T) (graph_closed T ht)
    ((matrixTangent (graph T)).smul_mem t Z.property)
  change graph T g = exp ((t • Z.val.1.1, t • Z.val.1.2), t • Z.val.2) at hg
  rw [prod_exp,prod_exp] at hg
  refine ⟨g,?_⟩
  change eval T g = exp (t • Z.val.1.1,t • Z.val.2)
  rw [prod_exp]
  exact congrArg (fun a : R.A × Operator V => (a.1.1,a.2)) hg

def Stable (M : Submodule ℂ (Pair R V)) : Prop :=
  ∀ g : R.Points, ∀ z ∈ M, eval T g * z * eval T g⁻¹ ∈ M

theorem stable_lie (ht : Regular T) : Stable T (lie T) := by
  let _ : CompleteSpace (Pair R V) := FiniteDimensional.completeSpace ℂ _
  let _ : NormedAlgebra ℚ (Pair R V) := NormedAlgebra.restrictScalars ℚ ℂ _
  intro g Z hZ
  rw [lie_iff_pair T ht] at hZ ⊢
  intro t
  obtain ⟨k,hk⟩ := hZ t
  refine ⟨g * k * g⁻¹,?_⟩
  let a : (Pair R V)ˣ := ⟨eval T g,eval T g⁻¹,by rw [← map_mul,mul_inv_cancel,map_one],
    by rw [← map_mul,inv_mul_cancel,map_one]⟩
  rw [map_mul,map_mul,hk,← smul_mul_assoc, ← mul_smul_comm]
  exact (exp_units_conj a (t • Z)).symm

private theorem commutator {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [FiniteDimensional ℂ A] (M : Submodule ℂ A) (X Y : A)
    (h : ∀ t : ℂ, exp (t • X) * Y * exp ((-t) • X) ∈ M) :
    X * Y - Y * X ∈ M := by
  let _ : CompleteSpace A := FiniteDimensional.completeSpace ℂ _
  have he := hasDerivAt_exp_smul_const X (0 : ℂ)
  have hne := hasDerivAt_exp_smul_const (-X) (0 : ℂ)
  have hd := (he.mul_const Y).mul hne
  simp only [zero_smul, exp_zero,one_mul,mul_one,mul_neg,← sub_eq_add_neg] at hd
  apply (Submodule.Quotient.mk_eq_zero M).mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  let q := LinearMap.toContinuousLinearMap (l.comp M.mkQ)
  have hz : (fun t : ℂ => q (exp (t • X) * Y * exp (t • -X))) = fun _ => 0 := by
    funext t
    refine (congrArg l ?_).trans (map_zero l)
    apply (Submodule.Quotient.mk_eq_zero M).mpr
    rw [smul_neg,← neg_smul]
    exact h t
  have dq := q.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hd
  simp only [Function.comp_def,Pi.mul_apply] at dq
  rw [hz] at dq
  exact dq.unique (hasDerivAt_const _ _)

theorem Stable.lie_closed (ht : Regular T)
    {M : Submodule ℂ (Pair R V)} (hm : Stable T M)
    {X Y : Pair R V} (hX : X ∈ lie T) (hY : Y ∈ M) : X * Y - Y * X ∈ M := by
  let _ : CompleteSpace (Pair R V) := FiniteDimensional.completeSpace ℂ _
  let _ : NormedAlgebra ℚ (Pair R V) := NormedAlgebra.restrictScalars ℚ ℂ _
  refine commutator M X Y ?_
  intro t
  obtain ⟨g,hg⟩ := (lie_iff_pair T ht X).mp hX t
  have hgi : eval T g⁻¹ = exp ((-t) • X) := by
    calc
      _ = eval T g⁻¹ * (eval T g * exp ((-t) • X)) := by
        rw [hg,neg_smul,← exp_add_of_commute (Commute.refl _).neg_right,
          add_neg_cancel,exp_zero,mul_one]
      _ = _ := by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  rw [← hg,← hgi]
  exact hm g Y hY

theorem first_faithful (ht : Regular T)
    (Z : Pair R V) (hz : Z ∈ lie T) (h0 : Z.1 = 0) : Z = 0 := by
  let _ : CompleteSpace (Operator V) := FiniteDimensional.completeSpace ℂ _
  have ht' := (lie_iff T ht Z.1 Z.2).mp hz
  have h : (fun t : ℂ => exp (t • Z.2)) = fun _ => 1 := by
    funext t
    obtain ⟨g,hg,hg'⟩ := ht' t
    have eg : g = 1 := by
      apply Subtype.ext
      rw [← hg,h0]
      apply Units.ext
      simp [line]
    rw [hg',eg,map_one,map_one]
  have dh := hasDerivAt_exp_smul_const Z.2 (0 : ℂ)
  rw [h,zero_smul ℂ Z.2,exp_zero,one_mul] at dh
  exact Prod.ext h0 (dh.unique (hasDerivAt_const _ _))

theorem action_range (ht : Regular T) (M : Submodule ℂ V)
    (hm : ∀ g : R.Points, ∀ v : V, T g v - v ∈ M)
    (Z : Pair R V) (hz : Z ∈ lie T) (v : V) : Z.2 v ∈ M := by
  let _ : CompleteSpace (Operator V) := FiniteDimensional.completeSpace ℂ _
  apply (Submodule.Quotient.mk_eq_zero M).mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  let q := LinearMap.toContinuousLinearMap (l.comp M.mkQ)
  let P := q.comp (ContinuousLinearMap.apply ℂ V v)
  have he : (fun t : ℂ => P (exp (t • Z.2))) = fun _ => q v := by
    funext t
    obtain ⟨g,_,hg⟩ := (lie_iff T ht Z.1 Z.2).mp hz t
    rw [hg]
    change q (T g v) = q v
    rw [← sub_eq_zero,← map_sub]
    exact (congrArg l ((Submodule.Quotient.mk_eq_zero M).mpr (hm g v))).trans (map_zero l)
  have dh := P.hasFDerivAt.comp_hasDerivAt (0 : ℂ)
    (hasDerivAt_exp_smul_const Z.2 (0 : ℂ))
  simp only [Function.comp_def] at dh
  rw [he,zero_smul ℂ Z.2,exp_zero,one_mul] at dh
  exact dh.unique (hasDerivAt_const _ _)

end ComplexFiberBundle.Geometry.HarmonicMetrics.AlgebraicTangents
end
