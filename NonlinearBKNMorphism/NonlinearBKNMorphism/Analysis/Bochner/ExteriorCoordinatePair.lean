import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume

/-!
# A decomposable two-form in a paired coframe

Expanding the product of two degree-one elements gives diagonal
blocks and pairs of off-diagonal blocks. Anticommutation combines
each pair into the four minors in the two-form convention.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open HermitianTwoForm

variable {n : ℕ}

private lemma sum_paired_blocks {R : Type*} [AddCommMonoid R] (t : Fin n → Fin n → R) :
    (∑ i, ∑ j, t i j) =
      (∑ i, t i i) + ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), (t i j + t j i) := by
  have step (i : Fin n) : (∑ j, t i j) = t i i +
      ((∑ j, if i < j then t i j else 0) + ∑ j, if j < i then t i j else 0) := by
    have e : t i i = ∑ j, if i = j then t i j else 0 := by simp
    rw [e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  simp_rw [step, Finset.sum_add_distrib, Finset.sum_filter]
  rw [Finset.sum_comm (f := fun i j => if j < i then t i j else 0)]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e f : Fin n → E) (x y : Fin n → Module.Dual ℝ E)

local notation "ιₑ" => ExteriorAlgebra.ι ℝ

private lemma degree_one_swap (u v : Module.Dual ℝ E) : ιₑ u * ιₑ v = -(ιₑ v * ιₑ u) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u v)

private def coordinatePart (ℓ : Module.Dual ℝ E) (i : Fin n) :
    ExteriorAlgebra ℝ (Module.Dual ℝ E) :=
  ℓ (e i) • ιₑ (x i) + ℓ (f i) • ιₑ (y i)

private theorem coordinate_expansion
    (h : ∀ v : E, ∑ i, (x i v • e i + y i v • f i) = v) (ℓ : Module.Dual ℝ E) :
    ιₑ ℓ = ∑ i, coordinatePart e f x y ℓ i := by
  have eℓ : ℓ = ∑ i, (ℓ (e i) • x i + ℓ (f i) • y i) := by
    ext v
    have a := congrArg ℓ (h v)
    simpa only [map_sum, map_add, map_smul, smul_eq_mul, LinearMap.sum_apply,
      LinearMap.add_apply, LinearMap.smul_apply, mul_comm] using a.symm
  exact (congrArg (ExteriorAlgebra.ι ℝ) eℓ).trans (by
    simp only [map_sum, map_add, map_smul, coordinatePart])

private theorem coordinate_product (ℓ k : Module.Dual ℝ E) (i j : Fin n) :
    coordinatePart e f x y ℓ i * coordinatePart e f x y k j =
      (ℓ (e i) * k (e j)) • (ιₑ (x i) * ιₑ (x j)) +
      (ℓ (e i) * k (f j)) • (ιₑ (x i) * ιₑ (y j)) +
      (ℓ (f i) * k (e j)) • (ιₑ (y i) * ιₑ (x j)) +
      (ℓ (f i) * k (f j)) • (ιₑ (y i) * ιₑ (y j)) := by
  rw [coordinatePart, coordinatePart, add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc]
  simp only [mul_smul_comm, smul_smul, add_assoc]

/-- The determinant of a pair of covectors represents their exterior
product. Only reconstruction of vectors by the paired coframe is used. -/
theorem exterior_coordinate_pair
    (h : ∀ v : E, ∑ i, (x i v • e i + y i v • f i) = v) (ℓ k : Module.Dual ℝ E) :
    let A (v w : E) := ℓ v * k w - ℓ w * k v
    HermitianTwoForm.form x y (fun i => A (e i) (f i))
      (fun i j => A (e i) (e j)) (fun i j => A (e i) (f j))
      (fun i j => A (f i) (e j)) (fun i j => A (f i) (f j)) =
      ιₑ ℓ * ιₑ k := by
  dsimp only
  symm
  rw [coordinate_expansion e f x y h ℓ, coordinate_expansion e f x y h k]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [sum_paired_blocks, form]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  · rw [coordinate_product, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
      degree_one_swap (y i) (x i)]
    rw [sub_smul]
    simp only [U, smul_zero, zero_add, add_zero, smul_neg, sub_eq_add_neg]
  · rw [coordinate_product e f x y ℓ k i j, coordinate_product e f x y ℓ k j i,
      degree_one_swap (x j) (x i), degree_one_swap (x j) (y i),
      degree_one_swap (y j) (x i), degree_one_swap (y j) (y i)]
    simp only [off, smul_neg, sub_smul]
    abel

/-- In the complex frame convention the paired coordinates are the
real and imaginary parts of the complex coordinate functions. -/
theorem exterior_covectors [Module ℂ E] [IsScalarTower ℝ ℂ E]
    (a : Module.Basis (Fin n) ℂ E) (ℓ k : Module.Dual ℝ E) :
    exterior a (fun v w => ℓ v * k w - ℓ w * k v) = ιₑ ℓ * ιₑ k := by
  refine exterior_coordinate_pair a (fun i => Complex.I • a i) (dx a) (dy a) ?_ ℓ k
  intro v
  refine Eq.trans ?_ (a.sum_repr v)
  refine Finset.sum_congr rfl fun i _ => ?_
  let z := a.repr v i
  change z.re • a i + z.im • (Complex.I • a i) = z • a i
  rw [← IsScalarTower.algebraMap_smul ℂ z.re, ← IsScalarTower.algebraMap_smul ℂ z.im]
  change (z.re : ℂ) • a i + (z.im : ℂ) • (Complex.I • a i) = _
  rw [← mul_smul, ← add_smul, Complex.re_add_im]

end NonlinearBKNMorphism.Bochner
