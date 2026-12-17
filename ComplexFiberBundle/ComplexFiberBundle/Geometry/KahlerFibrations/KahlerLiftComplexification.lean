import ComplexFiberBundle.Geometry.KahlerFibrations.MovingUnitaryFrames

noncomputable section
open scoped ContDiff
open NzLean.HolomorphicConnections.RealBundleTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {n m : ℕ}

private theorem scalarParts {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (c : ℂ) (v : E) : c • v = c.re • v + c.im • (Complex.I • v) := by
  calc
    c • v = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • v := by
      rw [Complex.re_add_im]
    _ = _ := by
      have hr (r : ℝ) (x : E) : (r : ℂ) • x = r • x := by
        have h₀ : r • (1 : ℂ) = (r : ℂ) := by
          apply Complex.ext <;> simp
        rw [← h₀,smul_assoc,one_smul]
      rw [add_smul,mul_smul,hr,hr]

/-- Twice the complex-linear extension of a real horizontal map, in the
pair of ordinary and conjugate base coordinates used by LiftMatrix. -/
private def doubledExtension (H : Coord n →L[ℝ] TotalModel n m) :
    (Coord n × Coord n) →ₗ[ℝ] TotalModel n m where
  toFun p := H (p.1 + star p.2) - Complex.I • H (Complex.I • (p.1 - star p.2))
  map_add' := by
    intro p q
    change H (p.1 + q.1 + star (p.2 + q.2)) -
      Complex.I • H (Complex.I • (p.1 + q.1 - star (p.2 + q.2))) =
      (H (p.1 + star p.2) - Complex.I • H (Complex.I • (p.1 - star p.2))) +
      (H (q.1 + star q.2) - Complex.I • H (Complex.I • (q.1 - star q.2)))
    simp only [star_add,smul_add,smul_sub,map_add,map_sub]
    abel
  map_smul' := by
    intro r p
    have hs : star (r • p.2) = r • star p.2 := by
      funext k
      change star (r • p.2 k) = r • star (p.2 k)
      rw [star_smul,star_trivial]
    change H (r • p.1 + star (r • p.2)) -
      Complex.I • H (Complex.I • (r • p.1 - star (r • p.2))) =
      r • (H (p.1 + star p.2) - Complex.I • H (Complex.I • (p.1 - star p.2)))
    rw [hs,← smul_add,← smul_sub,smul_comm Complex.I r,map_smul,map_smul,
      smul_comm Complex.I r,smul_sub r]

private theorem doubledExtension_I (H : Coord n →L[ℝ] TotalModel n m)
    (p : Coord n × Coord n) :
    doubledExtension H (Complex.I • p) = Complex.I • doubledExtension H p := by
  have hi : star Complex.I = -Complex.I := Complex.conj_I
  have hs : star (Complex.I • p.2) = -(Complex.I • star p.2) := by
    funext k
    change star (Complex.I * p.2 k) = -(Complex.I * star (p.2 k))
    rw [star_mul,hi,mul_comm,neg_mul]
  change H (Complex.I • p.1 + star (Complex.I • p.2)) -
      Complex.I • H (Complex.I • (Complex.I • p.1 - star (Complex.I • p.2))) =
    Complex.I • (H (p.1 + star p.2) - Complex.I • H (Complex.I • (p.1 - star p.2)))
  rw [hs,← sub_eq_add_neg,← smul_sub,sub_neg_eq_add,← smul_add,
    smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,smul_neg,sub_neg_eq_add,
    smul_sub Complex.I (H (p.1 + star p.2)),smul_smul,Complex.I_mul_I,
    neg_one_smul,sub_neg_eq_add,add_comm]

private theorem realBlock_surjective (n m : ℕ) :
    Function.Surjective (realBlock (n := n) (m := m)) := by
  intro H
  let K := doubledExtension H
  let L : (Coord n × Coord n) →ₗ[ℂ] TotalModel n m :=
    { toFun := K
      map_add' := K.map_add
      map_smul' := by
        intro c p
        change K (c • p) = c • K p
        rw [scalarParts c p,scalarParts c (K p),map_add,map_smul,map_smul]
        exact congrArg (fun v => c.re • K p + c.im • v) (doubledExtension_I H p) }
  refine ⟨(2 : ℝ)⁻¹ • L.toContinuousLinearMap,?_⟩
  apply ContinuousLinearMap.ext
  intro b
  change (2 : ℝ)⁻¹ • (H (b + star (star b)) -
    Complex.I • H (Complex.I • (b - star (star b)))) = H b
  rw [star_star,sub_self,smul_zero,map_zero,smul_zero,sub_zero,map_add,
    ← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem doubledParts_realBlock (L : LiftMatrix n m) (b : Coord n) :
    doubledParts (positive L b) = (realBlock L b,-realBlock L (Complex.I • b)) := by
  apply Prod.ext
  · exact (realBlock_apply L b).symm
  · rw [realBlock_apply L (Complex.I • b),positive_smul]
    change Complex.I • ((positive L b).2 - (positive L b).1) =
      -(Complex.I • (positive L b).1 + star Complex.I • (positive L b).2)
    have hi : star Complex.I = -Complex.I := Complex.conj_I
    rw [hi,neg_smul,smul_sub]
    abel

/-- Li–Sheng, Proposition 4.10, forward construction. Convert the real
splittings from existsLocalRealLift into the complexified lift matrices
of OneZeroConnection. The conversion is real continuous linear, so it
preserves smooth dependence and real partition-of-unity combinations.
The smooth decomposition of the original span condition and the global
assembly of these matrices remain separate steps. -/
theorem existsLiftComplexification (n m : ℕ) :
    ∃ C : (Coord n →L[ℝ] TotalModel n m) →L[ℝ] LiftMatrix n m,
      ∀ H : Coord n →L[ℝ] TotalModel n m,
        realBlock (C H) = H ∧
        ∀ b : Coord n, doubledParts (positive (C H) b) = (H b,-H (Complex.I • b)) := by
  let R : LiftMatrix n m →ₗ[ℝ] (Coord n →L[ℝ] TotalModel n m) :=
    { toFun := realBlock
      map_add' := by intros; apply ContinuousLinearMap.ext; intro; rfl
      map_smul' := by intros; apply ContinuousLinearMap.ext; intro; rfl }
  have hR : Function.Surjective R := realBlock_surjective n m
  obtain ⟨C,hC⟩ := LinearMap.exists_rightInverse_of_surjective R
    (LinearMap.range_eq_top.mpr hR)
  refine ⟨C.toContinuousLinearMap,?_⟩
  intro H
  have he : realBlock (C.toContinuousLinearMap H) = H :=
    DFunLike.congr_fun hC H
  refine ⟨he,?_⟩
  intro b
  rw [doubledParts_realBlock,he]

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport.Moving
end
