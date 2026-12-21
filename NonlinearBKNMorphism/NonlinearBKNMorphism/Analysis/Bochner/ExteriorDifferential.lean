import NonlinearBKNMorphism.Analysis.Bochner.ExteriorCofactor
import NonlinearBKNMorphism.Analysis.Bochner.PowerDifferential
import NonlinearBKNMorphism.Analysis.Bochner.KahlerBalance

/-!
# From the exterior derivative to oriented chart coefficients

An exterior algebra element on each tangent space gives an alternating
form in coordinates by evaluation on the inverse chart differential.
The vanishing of its Mathlib exterior derivative implies all the
coefficient equations, independently of the chart orientation.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Filter ExteriorAlgebra
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ}

/-- A chart representative of degree k by determinant evaluation. -/
def chartForm (k : ℕ) (R : E → E →L[ℝ] E) (U : E → ExteriorAlgebra ℝ (Module.Dual ℝ E))
    (y : E) : E [⋀^Fin k]→L[ℝ] ℝ :=
  (exteriorForm k (U y)).compContinuousLinearMap (R y)

theorem chartForm_apply (k : ℕ) (R : E → E →L[ℝ] E)
    (U : E → ExteriorAlgebra ℝ (Module.Dual ℝ E)) (y : E) (v : Fin k → E) :
    chartForm k R U y v = wedgeEval (R y ∘ v) (U y) := by
  change exteriorForm k (U y) (R y ∘ v) = _
  exact exteriorForm_apply _ _ _

omit [FiniteDimensional ℝ E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Every nonsingular normalized coefficient family has a nonzero
member at the point. This will detect the choice of orientation. -/
theorem power_nonzero {A : E → Matrix (Fin d) (Fin d) ℝ} {x : E} {a c : ℝ}
    (p : Fin d → Fin d → E → ℝ)
    (hd : 0 < d) (hc : c ≠ 0) (hm : (A x).det ≠ 0)
    (he : ∀ i j, KahlerMatrix.weighted A c i j x = a * p i j x) :
    ∃ i j, p i j x ≠ 0 := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hr : KahlerMatrix.root A x ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hm)).ne'
  by_contra! hz
  have eq : (A x)⁻¹ = 0 := by
    ext i j
    have h := he i j
    rw [KahlerMatrix.weighted, hz i j, mul_zero] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc)).resolve_left hr
  have h := Matrix.mul_nonsing_inv (A x) (isUnit_iff_ne_zero.mpr hm)
  rw [eq, mul_zero] at h
  exact zero_ne_one h

/-- The coordinate volume is signed. Dividing by that volume and
integrating against its absolute value gives a common sign at a point. -/
theorem chartForm_closed {k : ℕ} (hk : d = k + 2)
    (b : Fin d → E) (R : E → E →L[ℝ] E)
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
    (hz : extDeriv (chartForm k R U) x = 0) (j : Fin d) :
    ∑ i, fderiv ℝ (p i j) x (b i) = 0 := by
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
  refine hq.closed ha hp hn ?_ hz j
  filter_upwards [he, hv] with y hy hy'
  rcases lt_or_gt_of_ne hy' with h | h
  · right
    intro i j
    rw [hy, abs_of_neg h, mul_neg, div_mul_cancel₀ _ hy']
  · left
    intro i j
    rw [hy, abs_of_pos h, div_mul_cancel₀ _ hy']

end NonlinearBKNMorphism.Bochner
