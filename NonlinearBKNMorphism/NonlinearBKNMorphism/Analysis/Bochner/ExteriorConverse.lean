import NonlinearBKNMorphism.Analysis.Bochner.ExteriorDifferential
import Batteries.Tactic.OpenPrivate

/-!
# Zero column divergences imply closedness in a chart

The complementary components recover the exterior derivative on each
ordered list obtained by omitting one basis vector. Any injective list
of this length is obtained from one of these lists by a permutation.
-/

noncomputable section

namespace NonlinearBKNMorphism.Bochner

open Filter ExteriorAlgebra
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k d : ℕ}

/-- The codimension-one basis tests for an alternating map are sufficient. -/
theorem alternating_zero_of_succAbove (b : Module.Basis (Fin (k+1)) ℝ E)
    (A : E [⋀^Fin k]→L[ℝ] ℝ)
    (h : ∀ j : Fin (k+1), A (b ∘ j.succAbove) = 0) : A = 0 := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply b.ext_alternating
  intro v hv
  have hn : ¬Function.Surjective v := by
    intro hs
    have hc := Fintype.card_le_of_surjective v hs
    simp only [Fintype.card_fin] at hc
    omega
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  choose u hu using fun i => Fin.exists_succAbove_eq (hj i)
  have hi : Function.Injective u := fun i l hil => hv
    ((hu i).symm.trans ((congrArg j.succAbove hil).trans (hu l)))
  let σ := Equiv.ofBijective u ⟨hi,Finite.injective_iff_surjective.mp hi⟩
  have eq : (fun i => b (v i)) = (b ∘ j.succAbove) ∘ σ :=
    funext fun i => congrArg b (hu i).symm
  change A.toAlternatingMap (fun i => b (v i)) = 0
  rw [eq, AlternatingMap.map_perm,
    show A.toAlternatingMap (b ∘ j.succAbove) = 0 from h j, smul_zero]

namespace ComplementAt

open private signs from NonlinearBKNMorphism.Analysis.Bochner.PowerDifferential

/-- Both choices of the common orientation give the same converse. -/
theorem closed_of_divergence {b : Module.Basis (Fin (k+2)) ℝ E} {x : E}
    {α : E → E [⋀^Fin k]→L[ℝ] ℝ} {q p : Fin (k+2) → Fin (k+2) → E → ℝ}
    (h : ComplementAt b q α x) (ha : DifferentiableAt ℝ α x)
    (hp : ∀ i j, ContinuousAt (p i j) x) (hn : ∃ i j, p i j x ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, (∀ i j, p i j y = q i j y) ∨ (∀ i j, p i j y = -q i j y))
    (hdiv : ∀ j, ∑ i, fderiv ℝ (p i j) x (b i) = 0) : extDeriv α x = 0 := by
  obtain ⟨a,hne,hₐ⟩ := signs h ha hp hn hs
  apply alternating_zero_of_succAbove b
  intro j
  have he (i) : p i j =ᶠ[𝓝 x] a • q i j := hₐ.mono fun _ hy => hy i j
  have hf (i) := (he i).fderiv_eq (𝕜 := ℝ)
  have hz := hdiv j
  simp_rw [hf, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    smul_eq_mul, ← Finset.mul_sum, h.differential ha j] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hne)).resolve_left (by simp)

end ComplementAt

variable [FiniteDimensional ℝ E]

/-- Recover closedness of the actual chart form from all the divergence
equations for its complementary coefficients. -/
theorem chartForm_closed_of_divergence (hk : d = k + 2)
    (b : Module.Basis (Fin d) ℝ E) (R : E → E →L[ℝ] E)
    (U : E → ExteriorAlgebra ℝ (Module.Dual ℝ E))
    (l : E → Fin d → Module.Dual ℝ E) (vol : E → ℝ)
    (p : Fin d → Fin d → E → ℝ) {x : E}
    (hd : ∀ᶠ y in 𝓝 x, ∀ i j, l y i (R y (b j)) = if i = j then 1 else 0)
    (hv : ∀ᶠ y in 𝓝 x, vol y ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, ∀ i j,
      p i j y = wedgeEval (R y ∘ b) (ι ℝ (l y i) * ι ℝ (l y j) * U y) / vol y * |vol y|)
    (hp : ∀ i j, ContinuousAt (p i j) x)
    (hn : ∃ i j, p i j x ≠ 0)
    (ha : DifferentiableAt ℝ (chartForm k R U) x)
    (hdiv : ∀ j : Fin d, ∑ i, fderiv ℝ (p i j) x (b i) = 0) :
    extDeriv (chartForm k R U) x = 0 := by
  subst d
  let q (i j : Fin (k+2)) (y : E) :=
    wedgeEval (R y ∘ b) (ι ℝ (l y i) * ι ℝ (l y j) * U y)
  have hq : ComplementAt b q (chartForm k R U) x := by
    constructor
    · intro i
      filter_upwards with y
      simp only [q, ι_sq_zero, zero_mul, map_zero]
    · intro i a
      filter_upwards [hd] with y hy
      rw [chartForm_apply]
      exact wedgeEval_cofactor (R y ∘ b) (l y) hy (U y) i a
  refine hq.closed_of_divergence ha hp hn ?_ hdiv
  filter_upwards [he, hv] with y hy hy'
  rcases lt_or_gt_of_ne hy' with h | h
  · right
    intro i j
    rw [hy, abs_of_neg h, mul_neg, div_mul_cancel₀ _ hy']
  · left
    intro i j
    rw [hy, abs_of_pos h, div_mul_cancel₀ _ hy']

end NonlinearBKNMorphism.Bochner
