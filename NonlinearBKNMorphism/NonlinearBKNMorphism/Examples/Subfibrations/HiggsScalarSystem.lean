import NonlinearBKNMorphism.Examples.Subfibrations.HiggsMetric

/-!
# Reconstruction from the two line equations of Example 4.22

Given positive line metrics satisfying the scalar curvature equations,
their orthogonal sum solves the rank-two system. This separates the
remaining analytic existence question from the bundle calculations.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Arrow

open Matrix Complex Filter
open scoped Matrix ComplexConjugate Topology ContDiff

variable {S ι : Type*} [TopologicalSpace S] {E : Bundle S ι}
    (u : E.Arrow) (a b : ι → ℂ → ℂ)

def orthogonalSum : Field ι := fun i z => !![a i z,0;0,b i z]
def lineChern : Field ι := fun i z => !![chernLine (a i) z,0;0,chernLine (b i) z]
def lineAdjoint : Field ι := fun i z => !![0,0;u.adj (orthogonalSum a b) i z,0]

structure ScalarSolution : Prop where
  first : LineMetric E 0 a
  second : LineMetric E 1 b
  equations : ∀ i z, z ∈ (E.e i).target →
    curvature (a i) z + u.φ i z * u.adj (orthogonalSum a b) i z = 0 ∧
    curvature (b i) z - u.adj (orthogonalSum a b) i z * u.φ i z = 0

private theorem positive_diag {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    Positive !![x,0;0,y] := by
  intro v hv
  have h : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! he
    apply hv
    funext i
    fin_cases i <;> simp [he]
  have id (m z : ℂ) : (conj z * (m * z)).re = m.re * normSq z := by
    rw [mul_left_comm,mul_comm (conj z) z,Complex.mul_conj, mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,id]
  rcases h with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos hx (normSq_pos.mpr h))
      (mul_nonneg hy.le (normSq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hx.le (normSq_nonneg _))
      (mul_pos hy (normSq_pos.mpr h))

theorem orthogonal_metric (h : E.Split) (ha : LineMetric E 0 a) (hb : LineMetric E 1 b) :
    E.Metric (orthogonalSum a b) where
  hermitian i z hz := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [orthogonalSum,ha.real i z hz,hb.real i z hz]
  positive i z hz := positive_diag (ha.positive i z hz) (hb.positive i z hz)
  smooth i z hz j k := by
    fin_cases j <;> fin_cases k
    · exact ha.smooth i z hz
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact hb.smooth i z hz
  change i j x hi hj := by
    obtain ⟨h₁,h₂⟩ := h i j x hi hj
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [orthogonalSum,Matrix.mul_apply,Fin.sum_univ_two,h₁,h₂,ha.change i j x hi hj,
        hb.change i j x hi hj]

theorem orthogonal_equations (hs : u.ScalarSolution a b) :
    E.Equations u.θ (orthogonalSum a b) (lineChern a b) (u.lineAdjoint a b) where
  chern i z hz := by
    have ha : a i z ≠ 0 := by
      intro h
      have h' := hs.first.positive i z hz
      simp [h] at h'
    have hb : b i z ≠ 0 := by
      intro h
      have h' := hs.second.positive i z hz
      simp [h] at h'
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [orthogonalSum,lineChern,Matrix.mul_apply,Fin.sum_univ_two,dM,chernLine,ha,hb,
        diff,mul_inv_cancel_left₀]
  adjoint i z hz := by
    have hb : b i z ≠ 0 := by
      intro h
      have h' := hs.second.positive i z hz
      simp [h] at h'
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [orthogonalSum,lineAdjoint,Matrix.mul_apply,Fin.sum_univ_two,θ,adj,hb,
        mul_inv_cancel_left₀]
  hitchin i z hz := by
    obtain ⟨h₁,h₂⟩ := hs.equations i z hz
    ext p q
    fin_cases p <;> fin_cases q
    · simpa [lineChern,lineAdjoint,Matrix.mul_apply,Fin.sum_univ_two,θ,dM,curvature] using h₁
    · simp [lineChern,lineAdjoint,θ,dM,diff]
    · simp [lineChern,lineAdjoint,θ,dM,diff]
    · simpa [lineChern,lineAdjoint,Matrix.mul_apply,Fin.sum_univ_two,θ,dM,curvature,
        sub_eq_add_neg] using h₂

theorem harmonic_of_scalar (h : E.Split) (hs : u.ScalarSolution a b) :
    E.Harmonic u.θ (orthogonalSum a b) :=
  ⟨orthogonal_metric a b h hs.first hs.second,_,_,u.orthogonal_equations a b hs⟩

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Arrow
