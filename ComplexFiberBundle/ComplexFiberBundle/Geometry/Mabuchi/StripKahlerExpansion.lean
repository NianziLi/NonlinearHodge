import Mathlib
import ComplexFiberBundle.Geometry.Mabuchi.NormalizedMabuchiPullback

noncomputable section
open Filter
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open Metric Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform bounds on the value, first variation, and Taylor remainder
for displacements from a compact subset of the smooth locus. -/
theorem compact_taylor_bound {f : E → F} {U K : Set E} (ho : IsOpen U) (hK : IsCompact K)
    (hsub : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧ ∀ z ∈ K, ∀ h : E, ‖h‖ ≤ ε →
      ‖f (z+h)‖ ≤ C ∧ ‖f (z+h)-f z‖ ≤ C * ‖h‖ ∧
      ‖f (z+h)-f z-fderiv ℝ f z h‖ ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨ε,hε,hh⟩ := hK.exists_cthickening_subset_open ho hsub
  let T := cthickening ε K
  have hc : IsCompact T := hK.cthickening
  have ha (z : E) (hz : z ∈ T) : ContDiffAt ℝ ∞ f z :=
    hf.contDiffAt (ho.mem_nhds (hh hz))
  have hb (z : E) (hz : z ∈ T) : ContDiffAt ℝ ∞ (fderiv ℝ f) z :=
    (ha z hz).fderiv_right (by simp)
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (hf.continuousOn.mono hh)
  have h₁ : ContinuousOn (fderiv ℝ f) T :=
    fun z hz => (hb z hz).continuousAt.continuousWithinAt
  have h₂ : ContinuousOn (fderiv ℝ (fderiv ℝ f)) T :=
    fun z hz => ((hb z hz).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨N,hN⟩ := hc.exists_bound_of_continuousOn h₁
  obtain ⟨P,hP⟩ := hc.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ f)) (by exact h₂)
  let C := max (max 1 M) (max N P)
  have hC : 1 ≤ C := le_max_of_le_left (le_max_left _ _)
  refine ⟨C,ε,hC,hε,?_⟩
  intro z hz h ht
  let D := closedBall z ‖h‖
  have hz' : z ∈ D := mem_closedBall_self (norm_nonneg _)
  have ht' : z+h ∈ D := by simp [D,mem_closedBall,dist_eq_norm]
  have hi : D ⊆ T :=
    (closedBall_subset_closedBall ht).trans (closedBall_subset_cthickening hz ε)
  have hv : Convex ℝ D := convex_closedBall z _
  have hdf (y : E) (hy : y ∈ D) : DifferentiableAt ℝ f y :=
    (ha y (hi hy)).differentiableAt (by simp)
  refine ⟨(hM _ (hi ht')).trans (le_max_of_le_left (le_max_right _ _)),?_,?_⟩
  · have h₃ := hv.norm_image_sub_le_of_norm_fderiv_le hdf
      (fun y hy => (hN y (hi hy)).trans (show N ≤ C from
        le_max_of_le_right (le_max_left _ _))) hz' ht'
    simpa using h₃
  · let g := fun y => f y - fderiv ℝ f z y
    have hdg (y : E) (hy : y ∈ D) : DifferentiableAt ℝ g y :=
      (hdf y hy).sub (fderiv ℝ f z).differentiableAt
    have bd (y : E) (hy : y ∈ D) : ‖fderiv ℝ g y‖ ≤ C * ‖h‖ := by
      have bh := hv.norm_image_sub_le_of_norm_fderiv_le
        (fun a ha' => (hb a (hi ha')).differentiableAt (by simp))
        (fun a ha' => (hP a (hi ha')).trans (show P ≤ C from
          le_max_of_le_right (le_max_right _ _))) hz' hy
      have eg : HasFDerivAt g (fderiv ℝ f y - fderiv ℝ f z) y :=
        (hdf y hy).hasFDerivAt.sub (fderiv ℝ f z).hasFDerivAt
      rw [eg.fderiv]
      have hnorm : ‖y-z‖ ≤ ‖h‖ := by
        simpa only [dist_eq_norm] using mem_closedBall.mp hy
      exact bh.trans (mul_le_mul_of_nonneg_left hnorm (zero_le_one.trans hC))
    have hg := hv.norm_image_sub_le_of_norm_fderiv_le hdg bd hz' ht'
    have he : g (z+h) - g z = f (z+h) - f z - fderiv ℝ f z h := by
      dsimp only [g]
      rw [map_add]
      abel
    rw [he,add_sub_cancel_left,mul_assoc,← sq] at hg
    exact hg

omit [FiniteDimensional ℝ E] in
theorem centered_remainder {f : E → F} {C : ℝ} {z h : E}
    (hp : ‖f (z+h)-f z-fderiv ℝ f z h‖ ≤ C * ‖h‖ ^ 2)
    (hm : ‖f (z-h)-f z-fderiv ℝ f z (-h)‖ ≤ C * ‖h‖ ^ 2) :
    ‖f (z+h) + f (z-h) - f z - f z‖ ≤ 2*C * ‖h‖ ^ 2 := by
  have he : f (z+h) + f (z-h) - f z - f z =
      (f (z+h)-f z-fderiv ℝ f z h) + (f (z-h)-f z-fderiv ℝ f z (-h)) := by
    rw [map_neg]
    abel
  rw [he,mul_assoc,two_mul]
  exact (norm_add_le _ _).trans (add_le_add hp hm)

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open Set

variable {n : ℕ}

private theorem bilinear_eval_le {A : Bilinear n} {M : ℝ} (h : ‖A‖ ≤ M) (u v : Coord n) :
    A u (Complex.I • v) ≤ M * ‖u‖ * ‖v‖ := by
  have hI : ‖Complex.I • v‖ = ‖v‖ := by rw [norm_smul,Complex.norm_I,one_mul]
  have he := (A u).le_opNorm (Complex.I • v)
  rw [hI] at he
  exact (le_abs_self _).trans (he.trans (mul_le_mul_of_nonneg_right
    ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)))

/-- The two mixed terms contain differences of the coefficients, so each
has one power of the base displacement and one of the vector variation. -/
theorem shifted_bilinear_bound {A B O : Bilinear n} {C d : ℝ} (hc : 0 ≤ C)
    (h₀ : ‖A + B - O - O‖ ≤ 2*C*d^2) (h₁ : ‖A-B‖ ≤ 2*C*d) (h₂ : ‖A+B‖ ≤ 2*C)
    (w k : Coord n) :
    A (w+k) (Complex.I • (w+k)) + B (w-k) (Complex.I • (w-k)) ≤
      2 * O w (Complex.I • w) + 4*C * (d^2*‖w‖^2+‖k‖^2) := by
  have h := add_le_add (add_le_add (bilinear_eval_le h₀ w w) (bilinear_eval_le h₁ w k))
    (add_le_add (bilinear_eval_le h₁ k w) (bilinear_eval_le h₂ k k))
  simp only [sub_apply,add_apply] at h
  simp only [smul_add,smul_sub,map_add,map_sub,add_apply,
    sub_apply]
  have hy := mul_nonneg hc (sq_nonneg (d*‖w‖-‖k‖))
  linarith only [h,hy]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y}

/-- Uniform one-sided and symmetric control of a Kähler form in coordinates.
The symmetric estimate allows arbitrary variations of the vector, with no
smallness condition on its norm. -/
theorem strip_kahler_expansion (hΩ : Kahler Ω) (c : Patch n Y) (K : Set (Coord n))
    (hK : IsCompact K) (hsub : K ⊆ c.dom) :
    ∃ M ε : ℝ, 1 ≤ M ∧ 0 < ε ∧ ∀ z ∈ K, ∀ h : Coord n, ‖h‖ ≤ ε →
      (∀ w k : Coord n, Ω c (z+h) (w+k) (Complex.I • (w+k)) +
        Ω c (z-h) (w-k) (Complex.I • (w-k)) ≤
        2 * Ω c z w (Complex.I • w) + M * (‖h‖^2*‖w‖^2 + ‖k‖^2)) ∧
      (∀ w : Coord n, Ω c (z+h) w (Complex.I • w) ≤
        Ω c z w (Complex.I • w) + M * ‖h‖ * ‖w‖^2) := by
  obtain ⟨C,ε,hC,hε,hb⟩ := compact_taylor_bound c.openDom hK hsub (hΩ.1 c).1
  refine ⟨4*C,ε,by linarith,hε,?_⟩
  intro z hz h hh
  obtain ⟨hp,hp',hp''⟩ := hb z hz h hh
  have hm := hb z hz (-h) (by rwa [norm_neg])
  rw [norm_neg,← sub_eq_add_neg] at hm
  obtain ⟨hm,hm',hm''⟩ := hm
  constructor
  · apply shifted_bilinear_bound (zero_le_one.trans hC) (centered_remainder hp'' hm'')
    · have hdiff : Ω c (z+h) - Ω c (z-h) =
          (Ω c (z+h) - Ω c z) - (Ω c (z-h) - Ω c z) := by abel
      rw [hdiff,mul_assoc,two_mul]
      calc
        _ ≤ ‖Ω c (z+h) - Ω c z‖ + ‖Ω c (z-h) - Ω c z‖ :=
          norm_sub_le (Ω c (z+h) - Ω c z) (Ω c (z-h) - Ω c z)
        _ ≤ _ := add_le_add hp' hm'
    · rw [two_mul]
      calc
        _ ≤ ‖Ω c (z+h)‖ + ‖Ω c (z-h)‖ := norm_add_le (Ω c (z+h)) (Ω c (z-h))
        _ ≤ _ := add_le_add hp hm
  · intro w
    have he := bilinear_eval_le (hp'.trans (mul_le_mul_of_nonneg_right
      (show C ≤ 4*C by linarith) (norm_nonneg _))) w w
    rw [sub_apply,sub_apply,mul_assoc (4*C * ‖h‖),← sq] at he
    linarith

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
