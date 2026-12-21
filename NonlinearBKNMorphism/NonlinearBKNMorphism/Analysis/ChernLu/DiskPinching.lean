import NonlinearBKNMorphism.Analysis.ChernLu.NormalSchwarz

/-!
# Sectional pinching from the curvature of polydisks

For a tangent vector it suffices to find orthogonal components in at
most r disk directions, with curvature −1 on each factor and no mixed
components of curvature on their span. This input is pointwise. No
global choice of a family of such disks is required.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Schwarz Complex Bochner Finset
open scoped Manifold InnerProductSpace

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : KahlerTensor V) {r : ℕ}

/-- The algebraic restriction of the curvature tensor to a polydisk
through the given vector. Zero summands allow lower ranks. -/
def DiskDirections (r : ℕ) (v : V) : Prop :=
  ∃ e : Fin r → V, v = ∑ i, e i ∧
    (∀ i j, i ≠ j → ⟪e i,e j⟫_ℂ = 0) ∧
    (∀ i, 2 * T.K (e i) (e i) = ‖e i‖ ^ 4) ∧
    (∀ i j k l, i ≠ j ∨ i ≠ k ∨ i ≠ l → T.R (e i) (e j) (e k) (e l) = 0)

private theorem expand (e : Fin r → V) :
    T.K (∑ i, e i) (∑ i, e i) =
      ∑ i, ∑ j, ∑ k, ∑ l, (T.R (e i) (e j) (e k) (e l)).re := by
  have first (b c d : V) : T.R (∑ i, e i) b c d = ∑ i, T.R (e i) b c d := by
    let F : V →+ ℂ := {
      toFun a := T.R a b c d
      map_zero' := by simpa using T.mul₁ 0 0 b c d
      map_add' := fun a a' => T.add₁ a a' b c d }
    exact map_sum F e univ
  have second (a c d : V) : T.R a (∑ i, e i) c d = ∑ i, T.R a (e i) c d := by
    let F : V →+ ℂ := {
      toFun b := T.R a b c d
      map_zero' := by simpa using T.mul₂ 0 a 0 c d
      map_add' := fun b b' => T.add₂ b b' a c d }
    exact map_sum F e univ
  have third (a b d : V) : T.R a b (∑ i, e i) d = ∑ i, T.R a b (e i) d := by
    rw [T.symm₁,first]
    exact sum_congr rfl fun i _ => T.symm₁ _ _ _ _
  have fourth (a b c : V) : T.R a b c (∑ i, e i) = ∑ i, T.R a b c (e i) := by
    rw [T.symm₂,second]
    exact sum_congr rfl fun i _ => T.symm₂ _ _ _ _
  simp only [KahlerTensor.K,first,second,third,fourth,re_sum]

theorem disk_pinching (hr : 0 < r) (v : V) (hv : DiskDirections T r v) :
    1 / (2 * r : ℝ) * ‖v‖ ^ 4 ≤ T.K v v := by
  obtain ⟨e,rfl,ho,hk,hm⟩ := hv
  have hnorm : ‖∑ i, e i‖ ^ 2 = ∑ i, ‖e i‖ ^ 2 := by
    apply Complex.ofReal_inj.mp
    have hh (w : V) : (↑(‖w‖ ^ 2) : ℂ) = ⟪w,w⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    simp only [ofReal_sum,hh,sum_inner,inner_sum]
    refine sum_congr rfl fun i _ => ?_
    exact sum_eq_single_of_mem i (mem_univ i) fun j _ h => ho j i h
  have hcurv : T.K (∑ i, e i) (∑ i, e i) = ∑ i, T.K (e i) (e i) := by
    rw [expand]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · rw [sum_eq_single_of_mem i (mem_univ i)]
      · rw [sum_eq_single_of_mem i (mem_univ i)]
        · rfl
        · intro l _ hl
          rw [hm i i i l (Or.inr (Or.inr hl.symm)),zero_re]
      · intro k _ hj
        simp only [hm i i k _ (Or.inr (Or.inl hj.symm)),zero_re,sum_const_zero]
    · intro j _ hj
      simp only [hm i j _ _ (Or.inl hj.symm),zero_re,sum_const_zero]
  have hc : (∑ i, ‖e i‖ ^ 2) ^ 2 ≤ (r : ℝ) * ∑ i, ‖e i‖ ^ 4 := by
    have hh (t : ℝ) : (t ^ 2) ^ 2 = t ^ 4 := by ring
    have hp : (∑ i, ‖e i‖ ^ 2) ^ 2 ≤ (r : ℝ) * ∑ i, (‖e i‖ ^ 2) ^ 2 := by
      simpa using (sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin r => (1 : ℝ))
        (fun i => ‖e i‖ ^ 2))
    refine hp.trans_eq (congrArg ((r : ℝ) * ·) ?_)
    exact sum_congr rfl fun i _ => hh _
  rw [show ‖∑ i, e i‖ ^ 4 = (‖∑ i, e i‖ ^ 2)^2 by ring,hnorm,hcurv]
  have he : (∑ i, ‖e i‖ ^ 4) = 2 * ∑ i, T.K (e i) (e i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => (hk i).symm
  rw [he] at hc
  field_simp
  linarith

end Algebra

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) 1 M]
    (η : Subfibrations.TwoForm E M) (hη : Subfibrations.Hermitian (baseComplex E M) η)
    (hd : Subfibrations.ClosedTwo η)

theorem sectional_of_disks {r : ℕ} (hr : 0 < r)
    (h : ∀ y v, DiskDirections (Kahler.rawTensor η hη hd y) r v) :
    sectionalBound η hη (1 / (2 * r)) := by
  intro y v
  rw [curvature_identity η hη hd]
  linarith [disk_pinching _ hr v (h y v)]

end NonlinearBKNMorphism.ChernLu.Normal
