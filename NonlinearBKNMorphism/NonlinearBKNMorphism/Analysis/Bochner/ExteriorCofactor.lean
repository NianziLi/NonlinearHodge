import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume

/-!
# Cofactors of an exterior form

Evaluation on an ordered family of vectors extracts just the component
of the given degree. Left multiplication by a covector gives the
Laplace expansion along the first row. Applying it twice to two members
of a dual family computes the signs of all complementary minors.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open ExteriorAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {m n : ℕ}

private theorem wedgeEval_multi_ne (v : Fin n → E) (f : Fin m → Module.Dual ℝ E)
    (h : m ≠ n) : wedgeEval v (ιMulti ℝ m f) = 0 := by
  rw [wedgeEval, liftAlternating_apply_ιMulti, Pi.single_eq_of_ne h]
  rfl

private theorem prepend_covector (a : Module.Dual ℝ E) (f : Fin m → Module.Dual ℝ E) :
    ι ℝ a * ιMulti ℝ m f = ιMulti ℝ (m+1) (Matrix.vecCons a f) := by
  rw [ιMulti_succ_apply]
  rfl

/-- Expansion along the covector in the first slot. No homogeneity
assumption on the remaining exterior algebra element is needed. -/
theorem wedgeEval_ι_mul (v : Fin (n+1) → E) (a : Module.Dual ℝ E)
    (U : ExteriorAlgebra ℝ (Module.Dual ℝ E)) :
    wedgeEval v (ι ℝ a * U) =
      ∑ i : Fin (n+1), (-1 : ℝ) ^ (i : ℕ) * a (v i) * wedgeEval (v ∘ i.succAbove) U := by
  have he : (wedgeEval v).comp (LinearMap.mulLeft ℝ (ι ℝ a)) =
      ∑ i : Fin (n+1), ((-1 : ℝ) ^ (i : ℕ) * a (v i)) • wedgeEval (v ∘ i.succAbove) := by
    apply ExteriorAlgebra.lhom_ext
    intro m
    apply AlternatingMap.ext
    intro f
    change wedgeEval v (ι ℝ a * ιMulti ℝ m f) =
      (∑ i : Fin (n+1), ((-1 : ℝ) ^ (i : ℕ) * a (v i)) • wedgeEval (v ∘ i.succAbove)) (ιMulti ℝ m f)
    rw [prepend_covector]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases h : m = n
    · subst m
      simp only [wedgeEval_multi]
      rw [Matrix.det_succ_row_zero]
      rfl
    · rw [wedgeEval_multi_ne v _ (Nat.succ_ne_succ_iff.mpr h)]
      exact (Finset.sum_eq_zero fun i _ => by rw [wedgeEval_multi_ne _ _ h, mul_zero]).symm
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul] using DFunLike.congr_fun he U

/-- Evaluation of a single coordinate wedge omits the corresponding
vector and keeps the order of all remaining vectors. -/
theorem wedgeEval_ι_single (v : Fin (n+1) → E) (a : Module.Dual ℝ E)
    (U : ExteriorAlgebra ℝ (Module.Dual ℝ E)) (j : Fin (n+1))
    (h : ∀ i, a (v i) = if j = i then 1 else 0) :
    wedgeEval v (ι ℝ a * U) =
      (-1 : ℝ) ^ (j : ℕ) * wedgeEval (v ∘ j.succAbove) U := by
  rw [wedgeEval_ι_mul, Finset.sum_eq_single j]
  · rw [h, ite_eq_left rfl, mul_one]
  · intro i _ hij
    rw [h, ite_eq_right hij.symm, mul_zero, zero_mul]
  · simp

/-- Omit j first, then the k-th of the remaining vectors. The two
covectors occur in the opposite order in the exterior product. -/
theorem wedgeEval_cofactor (v : Fin (n+2) → E) (ℓ : Fin (n+2) → Module.Dual ℝ E)
    (h : ∀ i j, ℓ i (v j) = if i = j then 1 else 0)
    (U : ExteriorAlgebra ℝ (Module.Dual ℝ E)) (j : Fin (n+2)) (k : Fin (n+1)) :
    wedgeEval v (ι ℝ (ℓ (j.succAbove k)) * ι ℝ (ℓ j) * U) =
      -((-1 : ℝ) ^ (j : ℕ)) * (-1 : ℝ) ^ (k : ℕ) *
        wedgeEval ((v ∘ j.succAbove) ∘ k.succAbove) U := by
  have h' (i : Fin (n+1)) :
      ℓ (j.succAbove k) ((v ∘ j.succAbove) i) = if k = i then 1 else 0 := by
    simp only [Function.comp_apply, h, Fin.succAbove_right_inj]
  rw [eq_neg_of_add_eq_zero_left (ι_add_mul_swap (ℓ (j.succAbove k)) (ℓ j)),
    neg_mul, map_neg, mul_assoc, wedgeEval_ι_single v (ℓ j) _ j (h j),
    wedgeEval_ι_single _ _ U k h', ← mul_assoc, neg_mul, neg_mul]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem exists_exteriorForm (d : ℕ) (U : ExteriorAlgebra ℝ (Module.Dual ℝ V)) :
    ∃ α : V [⋀^Fin d]→L[ℝ] ℝ, ∀ v, α v = wedgeEval v U := by
  have hm : U ∈ Submodule.span ℝ
      (Set.range fun x : Σ m, (Fin m → Module.Dual ℝ V) => ιMulti ℝ x.1 x.2) := by
    rw [ιMulti_span]
    exact Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨m, f⟩, rfl⟩ := hx
    change ∃ α : V [⋀^Fin d]→L[ℝ] ℝ, ∀ v, α v = wedgeEval v (ιMulti ℝ m f)
    by_cases h : m = d
    · subst m
      let F : V [⋀^Fin d]→ₗ[ℝ] ℝ := Matrix.detRowAlternating.compLinearMap (LinearMap.pi f)
      have hc : Continuous F.toMultilinearMap := by
        change Continuous fun v : Fin d → V => (Matrix.of fun i j => f j (v i)).det
        exact Continuous.matrix_det (continuous_matrix fun i j =>
          (f j).continuous_of_finiteDimensional.comp (continuous_apply i))
      refine ⟨⟨⟨F.toMultilinearMap, hc⟩, F.map_eq_zero_of_eq'⟩, ?_⟩
      intro v
      rw [wedgeEval_multi, ← Matrix.det_transpose]
      rfl
    · exact ⟨0, fun v => (wedgeEval_multi_ne v f h).symm⟩
  | zero => exact ⟨0, fun v => (map_zero (wedgeEval v)).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨F, hF⟩ := hx
    obtain ⟨G, hG⟩ := hy
    refine ⟨F + G, fun v => ?_⟩
    rw [ContinuousAlternatingMap.add_apply, hF, hG, map_add]
  | smul r x _ hx =>
    obtain ⟨F, hF⟩ := hx
    refine ⟨r • F, fun v => ?_⟩
    rw [ContinuousAlternatingMap.smul_apply, hF, map_smul]

/-- The degree-`d` component as a continuous alternating form on a
finite-dimensional real vector space. -/
def exteriorForm (d : ℕ) (U : ExteriorAlgebra ℝ (Module.Dual ℝ V)) :
    V [⋀^Fin d]→L[ℝ] ℝ := (exists_exteriorForm d U).choose

@[simp] theorem exteriorForm_apply (d : ℕ) (U : ExteriorAlgebra ℝ (Module.Dual ℝ V))
    (v : Fin d → V) : exteriorForm d U v = wedgeEval v U :=
  (exists_exteriorForm d U).choose_spec v

end NonlinearBKNMorphism.Bochner
