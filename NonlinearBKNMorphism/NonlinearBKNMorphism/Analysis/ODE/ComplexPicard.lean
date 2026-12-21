import NonlinearBKNMorphism.Analysis.ComplexAnalysis.ComplexRadialPrimitive
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Local existence for complex ODEs by Picard iteration -/

noncomputable section

open Set Filter Metric
open scoped Topology BigOperators

namespace NonlinearHodge.PaperGeometry.ComplexODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Picard iterates with fixed initial value on the zero-centered time disk. -/
def picardIterate (F : ℂ × E → E) (y₀ : E) : ℕ → ℂ → E
  | 0 => fun _ => y₀
  | n + 1 => fun z => y₀ + radialPrimitive (fun w => F (w, picardIterate F y₀ n w)) z

/-- The initial value plus the sum of successive Picard differences. -/
def picardLimit (F : ℂ × E → E) (y₀ : E) (z : ℂ) : E :=
  y₀ + ∑' n, (picardIterate F y₀ (n + 1) z - picardIterate F y₀ n z)

omit [NormedSpace ℂ E] [CompleteSpace E] in
private theorem sum_successive_sub (v : ℕ → E) (n : ℕ) :
    (∑ i ∈ Finset.range n, (v (i + 1) - v i)) = v n - v 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    abel

/-- A holomorphic equation with a bounded and Lipschitz right-hand side on
a product of balls has a holomorphic solution on a sufficiently small complex
time disk. The solution is the limit of radial Picard iterates. -/
theorem picardLimit_on_disk (F : ℂ × E → E) (y₀ : E) {r R M L : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (small : r * M ≤ R) (contract : r * L < 1)
    (hol : ∀ z ∈ ball (0 : ℂ) r, ∀ y ∈ closedBall y₀ R, DifferentiableAt ℂ F (z, y))
    (bound : ∀ z ∈ ball (0 : ℂ) r, ∀ y ∈ closedBall y₀ R, ‖F (z, y)‖ ≤ M)
    (lip : ∀ z ∈ ball (0 : ℂ) r, ∀ y ∈ closedBall y₀ R, ∀ w ∈ closedBall y₀ R,
      ‖F (z, y) - F (z, w)‖ ≤ L * ‖y - w‖) :
    (∀ n z, z ∈ ball (0 : ℂ) r → picardIterate F y₀ n z ∈ closedBall y₀ R) ∧
    (∀ n z, z ∈ ball (0 : ℂ) r →
      ‖picardIterate F y₀ (n + 1) z - picardIterate F y₀ n z‖ ≤ (r * L) ^ n * (r * M)) ∧
    picardLimit F y₀ 0 = y₀ ∧
    ∀ z ∈ ball (0 : ℂ) r, picardLimit F y₀ z ∈ closedBall y₀ R ∧
      HasDerivAt (picardLimit F y₀) (F (z, picardLimit F y₀ z)) z := by
  let D := ball (0 : ℂ) r
  let p := picardIterate F y₀
  let rhs (n : ℕ) (z : ℂ) := F (z, p n z)
  let q := r * L
  have q0 : 0 ≤ q := mul_nonneg hr.le hL
  have integrand {n : ℕ} (hd : DifferentiableOn ℂ (p n) D)
      (hmem : ∀ z ∈ D, p n z ∈ closedBall y₀ R) : DifferentiableOn ℂ (rhs n) D := by
    intro z hz
    exact ((hol z hz _ (hmem z hz)).comp z
      (differentiableAt_id.prodMk (hd.differentiableAt (isOpen_ball.mem_nhds hz)))).differentiableWithinAt
  have stepDeriv {n : ℕ} (h : DifferentiableOn ℂ (rhs n) D) {z : ℂ} (hz : z ∈ D) :
      HasDerivAt (p (n + 1)) (rhs n z) z := by
    change HasDerivAt (fun x => y₀ + radialPrimitive (rhs n) x) (rhs n z) z
    exact (hasDerivAt_radialPrimitive (h.contDiffOn isOpen_ball) hz).const_add y₀
  have props (n : ℕ) : DifferentiableOn ℂ (p n) D ∧ ∀ z ∈ D, p n z ∈ closedBall y₀ R := by
    induction n with
    | zero => exact ⟨differentiableOn_const y₀, fun _ _ => mem_closedBall_self hR⟩
    | succ n ih =>
      constructor
      · exact fun z hz => (stepDeriv (integrand ih.1 ih.2) hz).differentiableAt.differentiableWithinAt
      · intro z hz
        have nz : ‖z‖ ≤ r := (show ‖z‖ < r by simpa [D, mem_ball, dist_zero_right] using hz).le
        have est := norm_radialPrimitive_le (fun w hw => bound w hw _ (ih.2 w hw)) hz
        rw [mem_closedBall, dist_eq_norm]
        change ‖y₀ + radialPrimitive (rhs n) z - y₀‖ ≤ R
        rw [add_sub_cancel_left]
        exact est.trans ((mul_le_mul_of_nonneg_right nz hM).trans small)
  let delta (n : ℕ) (z : ℂ) := p (n + 1) z - p n z
  let majorant (n : ℕ) := q ^ n * (r * M)
  have diffDelta (n : ℕ) : DifferentiableOn ℂ (delta n) D := (props (n + 1)).1.sub (props n).1
  have estDelta (n : ℕ) : ∀ (z : ℂ), z ∈ D → ‖delta n z‖ ≤ majorant n := by
    induction n with
    | zero =>
      intro z hz
      have nz : ‖z‖ ≤ r := (show ‖z‖ < r by simpa [D, mem_ball, dist_zero_right] using hz).le
      change ‖y₀ + radialPrimitive (rhs 0) z - y₀‖ ≤ q ^ 0 * (r * M)
      rw [add_sub_cancel_left, pow_zero, one_mul]
      exact (norm_radialPrimitive_le (fun w hw => bound w hw _ ((props 0).2 w hw)) hz).trans
        (mul_le_mul_of_nonneg_right nz hM)
    | succ n ih =>
      intro z hz
      have nz : ‖z‖ ≤ r := (show ‖z‖ < r by simpa [D, mem_ball, dist_zero_right] using hz).le
      change ‖y₀ + radialPrimitive (rhs (n + 1)) z - (y₀ + radialPrimitive (rhs n) z)‖ ≤
        majorant (n + 1)
      rw [add_sub_add_left_eq_sub, ← radialPrimitive_sub
        (integrand (props (n + 1)).1 (props (n + 1)).2).continuousOn
        (integrand (props n).1 (props n).2).continuousOn hz]
      have dom (w : ℂ) (hw : w ∈ D) : ‖rhs (n + 1) w - rhs n w‖ ≤ L * majorant n :=
        (lip w hw _ ((props (n + 1)).2 w hw) _ ((props n).2 w hw)).trans
          (mul_le_mul_of_nonneg_left (ih w hw) hL)
      have nonneg : 0 ≤ L * majorant n := mul_nonneg hL (mul_nonneg (pow_nonneg q0 _) (mul_nonneg hr.le hM))
      calc
        _ ≤ ‖z‖ * (L * majorant n) := norm_radialPrimitive_le dom hz
        _ ≤ r * (L * majorant n) := mul_le_mul_of_nonneg_right nz nonneg
        _ = majorant (n + 1) := by dsimp [majorant, q]; rw [pow_succ]; ring
  have summable : Summable majorant :=
    (summable_geometric_of_lt_one q0 contract).mul_right _
  let total (z : ℂ) := ∑' n, delta n z
  let y (z : ℂ) := y₀ + total z
  have diffTotal : DifferentiableOn ℂ total D :=
    Complex.differentiableOn_tsum_of_summable_norm summable diffDelta isOpen_ball estDelta
  refine ⟨fun n => (props n).2, estDelta, ?_, ?_⟩
  · change y 0 = y₀
    have atzero (n : ℕ) : p n 0 = y₀ := by
      cases n with
      | zero => rfl
      | succ n => exact add_eq_left.mpr (radialPrimitive_zero _)
    simp [y, total, delta, atzero]
  · change ∀ z ∈ ball (0 : ℂ) r, y z ∈ closedBall y₀ R ∧ HasDerivAt y (F (z, y z)) z
    intro z hz
    have ds : Summable (fun n => delta n z) :=
      summable.of_norm_bounded (fun n => estDelta n z hz)
    have lim : Tendsto (fun n => p n z) atTop (𝓝 (y z)) := by
      have h := ds.hasSum.tendsto_sum_nat.const_add y₀
      convert h using 1
      ext n
      change p n z = y₀ + ∑ i ∈ Finset.range n, (p (i + 1) z - p i z)
      rw [sum_successive_sub (fun i => p i z) n]
      change p n z = y₀ + (p n z - y₀)
      abel
    have ym : y z ∈ closedBall y₀ R :=
      isClosed_closedBall.mem_of_tendsto lim (Eventually.of_forall fun n => (props n).2 z hz)
    refine ⟨ym, ?_⟩
    have dl := (Complex.hasSum_deriv_of_summable_norm summable diffDelta isOpen_ball estDelta hz).tendsto_sum_nat
    have telDeriv (n : ℕ) : (∑ i ∈ Finset.range n, deriv (delta i) z) = deriv (p n) z := by
      calc
        _ = ∑ i ∈ Finset.range n, (deriv (p (i + 1)) z - deriv (p i) z) := by
          apply Finset.sum_congr rfl
          intro i _
          exact deriv_sub ((props _).1.differentiableAt (isOpen_ball.mem_nhds hz))
            ((props _).1.differentiableAt (isOpen_ball.mem_nhds hz))
        _ = _ := by rw [sum_successive_sub (fun i => deriv (p i) z) n]; simp [p, picardIterate]
    have dlim : Tendsto (fun n => deriv (p n) z) atTop (𝓝 (deriv total z)) := by
      simpa only [telDeriv] using dl
    have dlim' := dlim.comp (tendsto_add_atTop_nat 1)
    have rhsLim : Tendsto (fun n => rhs n z) atTop (𝓝 (F (z, y z))) :=
      (hol z hz (y z) ym).continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds lim)
    have eq : deriv total z = F (z, y z) := by
      apply tendsto_nhds_unique _ rhsLim
      convert dlim' using 1
      ext n
      exact (stepDeriv (integrand (props n).1 (props n).2) hz).deriv.symm
    rw [← eq]
    exact ((diffTotal.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).const_add y₀

/-- Existence of a complex ODE solution on a disk with the Picard bounds. -/
theorem exists_solution_on_disk (F : ℂ × E → E) (y₀ : E) {r R M L : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (small : r * M ≤ R) (contract : r * L < 1)
    (hol : ∀ z ∈ ball (0 : ℂ) r, ∀ y ∈ closedBall y₀ R, DifferentiableAt ℂ F (z, y))
    (bound : ∀ z ∈ ball (0 : ℂ) r, ∀ y ∈ closedBall y₀ R, ‖F (z, y)‖ ≤ M)
    (lip : ∀ z ∈ ball (0 : ℂ) r, ∀ y ∈ closedBall y₀ R, ∀ w ∈ closedBall y₀ R,
      ‖F (z, y) - F (z, w)‖ ≤ L * ‖y - w‖) :
    ∃ y : ℂ → E, y 0 = y₀ ∧
      ∀ z ∈ ball (0 : ℂ) r, y z ∈ closedBall y₀ R ∧ HasDerivAt y (F (z, y z)) z := by
  have h := picardLimit_on_disk F y₀ hr hR hM hL small contract hol bound lip
  exact ⟨picardLimit F y₀, h.2.2⟩

/-- The disk in Picard's theorem may have any center. -/
theorem exists_solution_centered_disk (F : ℂ × E → E) (z₀ : ℂ) (y₀ : E) {r R M L : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (small : r * M ≤ R) (contract : r * L < 1)
    (hol : ∀ z ∈ ball z₀ r, ∀ y ∈ closedBall y₀ R, DifferentiableAt ℂ F (z, y))
    (bound : ∀ z ∈ ball z₀ r, ∀ y ∈ closedBall y₀ R, ‖F (z, y)‖ ≤ M)
    (lip : ∀ z ∈ ball z₀ r, ∀ y ∈ closedBall y₀ R, ∀ w ∈ closedBall y₀ R,
      ‖F (z, y) - F (z, w)‖ ≤ L * ‖y - w‖) :
    ∃ y : ℂ → E, y z₀ = y₀ ∧
      ∀ z ∈ ball z₀ r, y z ∈ closedBall y₀ R ∧ HasDerivAt y (F (z, y z)) z := by
  let shift := fun p : ℂ × E => (z₀ + p.1, p.2)
  have dh : Differentiable ℂ shift :=
    ((differentiable_const z₀).add differentiable_fst).prodMk differentiable_snd
  have moved {z : ℂ} (hz : z ∈ ball 0 r) : z₀ + z ∈ ball z₀ r := by
    simpa [mem_ball, dist_eq_norm] using hz
  obtain ⟨g, hg, sol⟩ := exists_solution_on_disk (F ∘ shift) y₀ hr hR hM hL small contract
    (fun z hz w hw => (hol _ (moved hz) w hw).comp (z, w) (dh _))
    (fun z hz w hw => bound _ (moved hz) w hw)
    (fun z hz y hy w hw => lip _ (moved hz) y hy w hw)
  refine ⟨fun z => g (z - z₀), by simpa only [sub_self] using hg, ?_⟩
  intro z hz
  have hz' : z - z₀ ∈ ball (0 : ℂ) r := by
    simpa [mem_ball, dist_eq_norm] using hz
  refine ⟨(sol _ hz').1, ?_⟩
  have d : HasDerivAt (fun z => z - z₀) 1 z := (hasDerivAt_id z).sub_const z₀
  simpa [shift] using! ((sol _ hz').2.scomp z d)

/-- Uniform bounds for Picard iteration on a product of time and fiber
balls. The smaller time disk works simultaneously for initial values
within half the fiber radius. -/
structure LocalPicardBounds (F : ℂ × E → E) (z₀ : ℂ) (y₀ : E) (R : ℝ) where
  timeRadius : ℝ
  magnitude : ℝ
  lipschitz : ℝ
  time_pos : 0 < timeRadius
  time_le : timeRadius ≤ R
  magnitude_nonneg : 0 ≤ magnitude
  lipschitz_nonneg : 0 ≤ lipschitz
  small : timeRadius * magnitude ≤ R / 2
  contract : timeRadius * lipschitz < 1
  holomorphic (z) : z ∈ ball z₀ timeRadius → ∀ y ∈ closedBall y₀ R, DifferentiableAt ℂ F (z, y)
  bound (z) : z ∈ ball z₀ timeRadius → ∀ y ∈ closedBall y₀ R, ‖F (z, y)‖ ≤ magnitude
  lip (z) : z ∈ ball z₀ timeRadius → ∀ y ∈ closedBall y₀ R, ∀ w ∈ closedBall y₀ R,
    ‖F (z, y) - F (z, w)‖ ≤ lipschitz * ‖y - w‖

/-- The necessary Picard bounds follow by bounding the function and its
derivative on a smaller closed ball. -/
def localPicardBounds [ProperSpace E] (F : ℂ × E → E) (z₀ : ℂ) (y₀ : E)
    {ε : ℝ} (hε : 0 < ε) (regular : ContDiffOn ℂ 1 F (ball (z₀, y₀) ε)) :
    LocalPicardBounds F z₀ y₀ (ε / 2) := by
  refine Classical.choice (show Nonempty (LocalPicardBounds F z₀ y₀ (ε / 2)) from ?_)
  let R := ε / 2
  have hR : 0 < R := by dsimp [R]; positivity
  let K := closedBall (z₀, y₀) R
  have subs : K ⊆ ball (z₀, y₀) ε := closedBall_subset_ball (by dsimp [R]; linarith)
  have comp : IsCompact K := isCompact_closedBall _ _
  have hDiff (p : ℂ × E) (hp : p ∈ K) : DifferentiableAt ℂ F p :=
    (regular.differentiableOn (by decide)).differentiableAt (isOpen_ball.mem_nhds (subs hp))
  obtain ⟨M₀, hM₀⟩ := comp.bddAbove_image (regular.continuousOn.mono subs).norm
  have dcont := regular.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  obtain ⟨L₀, hL₀⟩ := comp.bddAbove_image (dcont.mono subs).norm
  let M := max 0 M₀
  let L := max 0 L₀
  have hM : 0 ≤ M := le_max_left _ _
  have hL : 0 ≤ L := le_max_left _ _
  have valueBound (p : ℂ × E) (hp : p ∈ K) : ‖F p‖ ≤ M :=
    (hM₀ (mem_image_of_mem _ hp)).trans (le_max_right _ _)
  have derivativeBound (p : ℂ × E) (hp : p ∈ K) : ‖fderiv ℂ F p‖ ≤ L :=
    (hL₀ (mem_image_of_mem _ hp)).trans (le_max_right _ _)
  let r := min R (min (R / (2 * (M + 1))) (1 / (L + 1)))
  have posM : 0 < M + 1 := by linarith
  have posL : 0 < L + 1 := by linarith
  have hr : 0 < r :=
    lt_min hR (lt_min (div_pos hR (mul_pos (by norm_num) posM)) (div_pos zero_lt_one posL))
  have hrR : r ≤ R := min_le_left _ _
  have small : r * M ≤ R / 2 := by
    have h : r ≤ R / (2 * (M + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have mul_bound := (le_div_iff₀ (mul_pos (by norm_num : 0 < (2 : ℝ)) posM)).mp h
    nlinarith
  have contract : r * L < 1 := by
    have h : r ≤ 1 / (L + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have mul_bound := (le_div_iff₀ posL).mp h
    nlinarith
  have point {z : ℂ} (hz : z ∈ ball z₀ r) {y : E} (hy : y ∈ closedBall y₀ R) : (z, y) ∈ K := by
    change dist (z, y) (z₀, y₀) ≤ R
    rw [Prod.dist_eq, max_le_iff]
    exact ⟨(mem_ball.mp hz).le.trans hrR, mem_closedBall.mp hy⟩
  refine ⟨⟨r, M, L, hr, hrR, hM, hL, small, contract,
    (fun _ hz _ hy => hDiff _ (point hz hy)), (fun _ hz _ hy => valueBound _ (point hz hy)), ?_⟩⟩
  intro z hz y hy w hw
  have H := Convex.norm_image_sub_le_of_norm_fderiv_le hDiff derivativeBound
    (convex_closedBall (z₀, y₀) R) (point hz hw) (point hz hy)
  rw [← dist_eq_norm (z, y) (z, w), dist_prod_same_left, dist_eq_norm y w] at H
  exact H

/-- A continuously complex-differentiable right-hand side near the initial
point has a local holomorphic integral curve. The solution stays in the
smaller fiber ball on its time disk. -/
theorem exists_solution_near [ProperSpace E] (F : ℂ × E → E) (z₀ : ℂ) (y₀ : E)
    {ε : ℝ} (hε : 0 < ε) (regular : ContDiffOn ℂ 1 F (ball (z₀, y₀) ε)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ε / 2 ∧ ∃ y : ℂ → E, y z₀ = y₀ ∧
      ∀ z ∈ ball z₀ r, y z ∈ closedBall y₀ (ε / 2) ∧ HasDerivAt y (F (z, y z)) z := by
  let data := localPicardBounds F z₀ y₀ hε regular
  have hR : 0 ≤ ε / 2 := by positivity
  exact ⟨data.timeRadius, data.time_pos, data.time_le,
    exists_solution_centered_disk F z₀ y₀ data.time_pos hR data.magnitude_nonneg data.lipschitz_nonneg
      (data.small.trans (by linarith)) data.contract data.holomorphic data.bound data.lip⟩

end NonlinearHodge.PaperGeometry.ComplexODE
