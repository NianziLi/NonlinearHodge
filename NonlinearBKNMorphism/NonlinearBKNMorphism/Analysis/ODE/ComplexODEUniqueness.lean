import NonlinearBKNMorphism.Analysis.ODE.ComplexParametricPicard
import Mathlib.Analysis.ODE.ExistUnique

/-! # Uniqueness for holomorphic ODEs along complex radial segments -/

noncomputable section

open Set Filter Metric
open scoped Topology NNReal

namespace NonlinearHodge.PaperGeometry.ComplexODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem radialSegment_mem {r : ℝ} {z : ℂ} (hz : z ∈ ball 0 r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * z ∈ ball 0 r := by
  rw [mem_ball, dist_zero_right] at hz ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz

/-- Two complex solutions with the same initial value agree on their
common time disk when the right-hand side is uniformly Lipschitz in the
state. Apply real ODE uniqueness along each radial segment. -/
theorem unique_on_disk {r : ℝ} {K : ℝ≥0} {S : Set E} {V : ℂ → E → E} {f g : ℂ → E}
    (lip : ∀ z ∈ ball 0 r, LipschitzOnWith K (V z) S)
    (hf : ∀ z ∈ ball 0 r, HasDerivAt f (V z (f z)) z)
    (hg : ∀ z ∈ ball 0 r, HasDerivAt g (V z (g z)) z)
    (hfs : MapsTo f (ball 0 r) S) (hgs : MapsTo g (ball 0 r) S)
    (initial : f 0 = g 0) : EqOn f g (ball 0 r) := by
  intro z hz
  let line : ℝ → ℂ := fun t => (t : ℂ) * z
  let W (t : ℝ) (x : E) := z • V (line t) x
  have dline (t : ℝ) : HasDerivAt line z t := by
    simpa only [line, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using!
      ((hasDerivAt_mul_const z : HasDerivAt (fun u : ℂ => u * z) z (t : ℂ)).scomp t
        Complex.ofRealCLM.hasDerivAt)
  have inside (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : line t ∈ ball 0 r :=
    radialSegment_mem hz ht
  have derivative {y : ℂ → E} (hy : ∀ w ∈ ball 0 r, HasDerivAt y (V w (y w)) w)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (y ∘ line) (W t ((y ∘ line) t)) t :=
    (hy _ (inside t ht)).scomp t (dline t)
  have c {y : ℂ → E} (hy : ∀ w ∈ ball 0 r, HasDerivAt y (V w (y w)) w) :
      ContinuousOn (y ∘ line) (Icc (0 : ℝ) 1) :=
    fun t ht => (derivative hy t ht).continuousAt.continuousWithinAt
  have hW (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      LipschitzOnWith (‖z‖₊ * K) (W t) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hL := (lip _ (inside t ⟨ht.1, ht.2.le⟩)).dist_le_mul x hx y hy
    rw [dist_eq_norm] at hL ⊢
    change ‖z • V (line t) x - z • V (line t) y‖ ≤ ((‖z‖₊ * K : ℝ≥0) : ℝ) * dist x y
    rw [← smul_sub, norm_smul, NNReal.coe_mul, coe_nnnorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left hL (norm_nonneg z)
  have toIcc {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have eq : EqOn (f ∘ line) (g ∘ line) (Icc (0 : ℝ) 1) :=
    ODE_solution_unique_of_mem_Icc_right (v := W) (s := fun _ => S) hW
      (c hf) (fun t ht => (derivative hf t (toIcc ht)).hasDerivWithinAt)
      (fun t ht => hfs (inside t (toIcc ht)))
      (c hg) (fun t ht => (derivative hg t (toIcc ht)).hasDerivWithinAt)
      (fun t ht => hgs (inside t (toIcc ht)))
      (by simpa [line] using initial)
  simpa [line] using eq (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)

/-- The continuous coefficient of a linear complex equation has a
Lipschitz bound on each smaller time disk. -/
theorem linear_unique_on_disk {r : ℝ} {A : ℂ → E →L[ℂ] E} {f g : ℂ → E}
    (continuous : ContinuousOn A (ball 0 r))
    (hf : ∀ z ∈ ball 0 r, HasDerivAt f (A z (f z)) z)
    (hg : ∀ z ∈ ball 0 r, HasDerivAt g (A z (g z)) z)
    (initial : f 0 = g 0) : EqOn f g (ball 0 r) := by
  intro z hz
  obtain ⟨ρ, hzρ, hρ⟩ := exists_between (show ‖z‖ < r by simpa using hz)
  have sub : closedBall (0 : ℂ) ρ ⊆ ball 0 r := closedBall_subset_ball hρ
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ρ).bddAbove_image (continuous.mono sub).norm
  let K : ℝ≥0 := ⟨max 0 M, le_max_left _ _⟩
  have lip (w : ℂ) (hw : w ∈ ball 0 ρ) : LipschitzOnWith K (A w) univ := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    refine ((A w).le_opNorm (x - y)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (hM (mem_image_of_mem _ (ball_subset_closedBall hw))).trans (le_max_right _ _)
  exact unique_on_disk lip (fun w hw => hf w (sub (ball_subset_closedBall hw)))
    (fun w hw => hg w (sub (ball_subset_closedBall hw)))
    (mapsTo_univ _ _) (mapsTo_univ _ _) initial (by simpa using hzρ)

end NonlinearHodge.PaperGeometry.ComplexODE
