import NonlinearBKNMorphism.Geometry.HarmonicMetrics.ExpPolynomialTwist

noncomputable section
open Polynomial NormedSpace Module LinearMap
open scoped ComplexConjugate
namespace ComplexFiberBundle.Geometry.HarmonicMetrics.ExpTwist

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

private lemma exp_eigen (X : V →L[ℂ] V) (v : V) (a : ℂ) (h : X v = a • v) (z : ℂ) :
    exp (z • X) v = Complex.exp (a*z) • v := by
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ _
  let e := ContinuousLinearMap.apply ℂ V v
  let s := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have h1 := e.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • X))
  have h2 := s.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (a*z))
  rw [Complex.exp_eq_exp_ℂ]
  refine h1.unique ?_
  change HasSum _ (s (exp (a*z)))
  convert h2 using 1
  funext n
  rw [map_smul,map_smul]
  congr 1
  change ((z • X)^n) v = (a*z)^n • v
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_smul,
      smul_apply,h,smul_smul,smul_smul,pow_succ]
    ring_nf

omit [FiniteDimensional ℂ V] in
private lemma exp_nilpoly (N : V →L[ℂ] V) (hn : IsNilpotent N)
    (l : Module.Dual ℂ V) (v : V) :
    ∃ p : ℂ[X], p.eval 0 = l v ∧ ∀ t : ℂ, p.eval t = l (exp (t • N) v) := by
  obtain ⟨m, hm⟩ := hn
  let B := fun k : ℕ => (k.factorial : ℂ)⁻¹ • N ^ k
  let p : ℂ[X] := ∑ k ∈ Finset.range m, X ^ k * C (l (B k v))
  have he (t : ℂ) : exp (t • N) = ∑ k ∈ Finset.range m, t ^ k • B k := by
    rw [exp_eq_tsum ℂ]
    have hl (k : ℕ) : (k.factorial : ℂ)⁻¹ • (t • N)^k = t^k • B k := by
      rw [_root_.smul_pow]
      exact smul_comm _ _ _
    simp only [hl]
    apply tsum_eq_sum
    intro k hk
    have hk' : m ≤ k := Nat.le_of_not_gt (fun e => hk (Finset.mem_range.mpr e))
    rw [show B k = 0 by simp [B,pow_eq_zero_of_le hk' hm],smul_zero]
  have he' (t : ℂ) : p.eval t = l (exp (t • N) v) := by
    rw [he]
    simp [p,eval_finsetSum]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  exact ⟨p,by simpa using he' 0,he'⟩

private lemma twist_eigen (X N S Y : V →L[ℂ] V) (h : X = N + S) (hn : IsNilpotent N)
    (hc : Commute N S) (l : Module.Dual ℂ V)
    (v : V) (a : ℂ) (hs : S v = a • v) (hy : Y v = conj a • v) :
    Twist (fun t => l (exp (t • X) v)) (fun t => l (exp (t • Y) v)) := by
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ _
  let _ : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℂ _
  obtain ⟨p,h0,hp⟩ := exp_nilpoly N hn l v
  have hx (t : ℂ) : l (exp (t • X) v) = Complex.exp (a*t) * p.eval t := by
    rw [h, smul_add, exp_add_of_commute ((hc.smul_left t).smul_right t),
      mul_apply_eq_comp, exp_eigen S v a hs,
      map_smul, map_smul, hp,smul_eq_mul]
  simp only [hx,exp_eigen Y v _ hy,map_smul,smul_eq_mul]
  simpa only [h0] using (twist_exp a).mul (twist_eval p)

omit [FiniteDimensional ℂ V] in
private lemma twist_span {X Y : V →L[ℂ] V} (l : Module.Dual ℂ V)
    {ι : Type*} [Fintype ι] (b : Basis ι ℂ V)
    (h : ∀ i, Twist (fun t : ℂ => l (exp (t • X) (b i)))
       (fun t => l (exp (t • Y) (b i)))) (v : V) :
    Twist (fun t => l (exp (t • X) v)) (fun t => l (exp (t • Y) v)) := by
  rw [← b.sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply twist_sum
  exact fun i _ => (twist_const (b.repr v i)).mul (h i)


def forgetNorm : (V →L[ℂ] V) ≃ₐ[ℂ] Module.End ℂ V where
  toFun X := X.toLinearMap
  invFun X := LinearMap.toContinuousLinearMap X
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

open Module.End Algebra
omit [FiniteDimensional ℂ V] in
private lemma dual_trace {ι : Type*} [Fintype ι] (b : Basis ι ℂ V) (μ : ι → ℂ)
    (N S Y : Module.End ℂ V)
    (hs : ∀ i, S (b i) = μ i • b i)
    (hy : ∀ i, Y (b i) = conj (μ i) • b i) (hn : IsNilpotent N) (hc : Commute N S)
    (hz : trace ℂ V ((N + S) * Y) = 0) : S = 0 := by
  classical
  have hny : Commute N Y := by
    suffices Y ∈ Algebra.adjoin ℂ {S} from commute_of_mem_adjoin_singleton_of_commute this hc
    rw [adjoin_singleton_eq_range_aeval]
    obtain ⟨q,hq⟩ : ∃ q : ℂ[X], ∀ i, q.eval (μ i) = conj (μ i) :=
      (Polynomial.exists_eval_eq_iff μ (fun i => conj (μ i))).mpr (by aesop)
    refine ⟨q,b.ext fun i => ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_apply_of_mem_apply_eq_smul (hs i),hq,hy]
  have hn0 : trace ℂ V (N * Y) = 0 :=
    (isNilpotent_trace_of_isNilpotent (hny.isNilpotent_mul_right hn)).eq_zero
  have hs0 : trace ℂ V (S * Y) = ∑ i, conj (μ i) * μ i := by
    rw [trace_eq_matrix_trace _ b, Matrix.trace]
    exact Finset.sum_congr rfl (by simp [toMatrix_apply,hy,hs])
  rw [add_mul, map_add, hn0, zero_add, hs0] at hz
  have hz' : ∑ i, Complex.normSq (μ i) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_zero,← hz]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, Complex.mul_conj]
  apply b.ext
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Complex.normSq_nonneg (μ j))).mp hz' i (Finset.mem_univ _)
  simp [hs,Complex.normSq_eq_zero.mp hi]

/-- The conjugate spectrum of the semisimple part preserves relations on
one-parameter subgroups and detects non-nilpotent tangent vectors by trace. -/
theorem exp_twist (X : V →L[ℂ] V) :
    ∃ Y : V →L[ℂ] V,
      (∀ (l : Module.Dual ℂ V) (v : V),
        Twist (fun t => l (exp (t • X) v)) (fun t => l (exp (t • Y) v))) ∧
      (trace ℂ V (X.toLinearMap * Y.toLinearMap) = 0 → IsNilpotent X.toLinearMap) := by
  classical
  obtain ⟨n,hn,s,hs,hnil,hss,he⟩ := Module.End.exists_isNilpotent_isSemisimple (f := (X.toLinearMap : Module.End ℂ V))
  have hc : Commute n s :=
    commute_of_mem_adjoin_singleton_of_commute hs (commute_of_mem_adjoin_self hn).symm
  let d := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    s.eigenspaces_iSupIndep hss.iSup_eigenspace_eq_top
  let I := (a : ℂ) × Fin (finrank ℂ (s.eigenspace a))
  let v : Basis I ℂ V := d.collectedBasis fun a => finBasis ℂ (s.eigenspace a)
  let _ : Fintype I := FiniteDimensional.fintypeBasisIndex v
  let μ : I → ℂ := Sigma.fst
  have hsv (i : I) : s (v i) = μ i • v i :=
    mem_eigenspace_iff.mp (d.collectedBasis_mem _ i)
  let y : Module.End ℂ V := (Matrix.diagonal (fun i => conj (μ i))).toLin v v
  have hyv (i : I) : y (v i) = conj (μ i) • v i :=
    mem_eigenspace_iff.mp (hasEigenvector_toLin_diagonal _ i v).1
  refine ⟨forgetNorm.symm y, ?_, ?_⟩
  · intro l w
    refine twist_span l v (fun i => ?_) w
    exact twist_eigen X (forgetNorm.symm n) (forgetNorm.symm s) _
      (congrArg (fun A => forgetNorm.symm A) he)
      (hnil.map forgetNorm.symm) (hc.map forgetNorm.symm) l _ (μ i) (hsv i) (hyv i)
  · intro hz
    rw [he] at hz ⊢
    rw [dual_trace v μ n s y hsv hyv hnil hc hz, add_zero]
    exact hnil

end ComplexFiberBundle.Geometry.HarmonicMetrics.ExpTwist
end
