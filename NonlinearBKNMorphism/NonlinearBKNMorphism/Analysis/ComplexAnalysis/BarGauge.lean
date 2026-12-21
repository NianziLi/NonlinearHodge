import NonlinearBKNMorphism.Analysis.ComplexAnalysis.BarMatrices

/-!
# Flatness under a change of frame

For the equation ∂̄U = AU the curvature uses the commutator
with a minus sign. Differentiating the equation U A′ = AU − ∂̄U
avoids any formula for the derivative of the inverse.
-/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault

open Filter Set
open scoped Matrix.Norms.Elementwise ContDiff ComplexConjugate Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {x : E}

variable [NormedSpace ℂ E]
    {A : E → E → Square n} {U : E → Square n}

/-- Pointwise smoothness and the integrability equations, on constant
directions in an open coordinate set. -/
structure FlatAt (A : E → E → Square n) (x : E) : Prop where
  smooth : ∀ v, ContDiffAt ℝ ∞ (fun y => A y v) x
  add : ∀ u v, A x (u+v) = A x u + A x v
  smul : ∀ (c : ℂ) v, A x (c • v) = conj c • A x v
  flat : ∀ u v, barD (fun y => A y v) x u - barD (fun y => A y u) x v =
    A x u * A x v - A x v * A x u

/-- Change of coefficients by a matrix of column vectors. -/
def gauge (A : E → E → Square n) (U : E → Square n) (x v : E) : Square n :=
  (U x)⁻¹ * (A x v * U x - barD U x v)

theorem gauge_eq (A : E → E → Square n) (hu : IsUnit (U x)) (v : E) :
    U x * gauge A U x v = A x v * U x - barD U x v :=
  Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)

theorem gauge_eq_zero_iff (A : E → E → Square n) (hu : IsUnit (U x)) (v : E) :
    gauge A U x v = 0 ↔ barD U x v = A x v * U x := by
  rw [← hu.mul_right_inj, gauge_eq A hu, mul_zero, sub_eq_zero, eq_comm]

theorem FlatAt.gauge_smooth (h : FlatAt A x)
    (hU : ContDiffAt ℝ ∞ U x) (hu : IsUnit (U x)) (v : E) :
    ContDiffAt ℝ ∞ (fun y => gauge A U y v) x :=
  matrix_mul_smooth (matrix_inv_smooth hU hu)
    ((matrix_mul_smooth (h.smooth v) hU).sub (contDiffAt_barD hU v))

variable [IsScalarTower ℝ ℂ E]

theorem FlatAt.gauge_derivative (h : FlatAt A x)
    (hU : ContDiffAt ℝ ∞ U x) (hu : IsUnit (U x)) (u v : E) :
    barD U x u * gauge A U x v + U x * barD (fun y => gauge A U y v) x u =
      (barD (fun y => A y v) x u * U x + A x v * barD U x u) -
        barD (fun y => barD U y v) x u := by
  have he : (fun y => U y * gauge A U y v) =ᶠ[𝓝 x]
      (fun y => A y v * U y - barD U y v) :=
    (matrix_eventually_unit hU.continuousAt hu).mono fun _ hy => gauge_eq A hy v
  have hd := barD_congr he u
  have dU := hU.differentiableAt (by simp)
  rw [barD_matrix_mul dU ((h.gauge_smooth hU hu v).differentiableAt (by simp)),
    barD_sub ((matrix_mul_smooth (h.smooth v) hU).differentiableAt (by simp))
      ((contDiffAt_barD hU v).differentiableAt (by simp)),
    barD_matrix_mul ((h.smooth v).differentiableAt (by simp)) dU] at hd
  exact hd

private theorem change_flat_algebra {R : Type*} [Ring R]
    {g a b c d u v i j k l m : R}
    (hg : IsUnit g) (hc : g * c = a * g - u) (hd : g * d = b * g - v)
    (hi : u * d + g * k = (i * g + b * u) - m)
    (hj : v * c + g * l = (j * g + a * v) - m)
    (he : i - j = a * b - b * a) :
    k - l = c * d - d * c := by
  have hu : u = a * g - g * c := by rw [hc,sub_sub_cancel]
  have hv : v = b * g - g * d := by rw [hd,sub_sub_cancel]
  have hi' : i = a * b - b * a + j := (sub_eq_iff_eq_add.mp he)
  apply hg.mul_right_inj.mp
  rw [mul_sub,eq_sub_of_add_eq' hi,eq_sub_of_add_eq' hj,hu,hv,hi']
  simp only [add_mul,sub_mul,mul_sub,mul_assoc]
  abel

theorem FlatAt.gauge_flat (h : FlatAt A x)
    (hU : ContDiffAt ℝ ∞ U x) (hu : IsUnit (U x)) : FlatAt (gauge A U) x where
  smooth := h.gauge_smooth hU hu
  add u v := by
    simp only [gauge,h.add,barD_add_dir,add_mul,add_sub_add_comm,mul_add]
  smul c v := by
    rw [gauge,gauge,h.smul,barD_smul_dir,Matrix.smul_mul,← smul_sub,Matrix.mul_smul]
  flat u v := by
    have hj := h.gauge_derivative hU hu v u
    rw [barD_comm (hU.of_le (by simp)) v u] at hj
    exact change_flat_algebra hu (gauge_eq A hu u) (gauge_eq A hu v)
      (h.gauge_derivative hU hu u v) hj (h.flat u v)

end NonlinearBKNMorphism.Dolbeault
