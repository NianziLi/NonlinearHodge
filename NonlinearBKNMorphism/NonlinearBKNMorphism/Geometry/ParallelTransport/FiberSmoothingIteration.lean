import Mathlib.Tactic.Abel
import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberSmoothingConvolution

/-! # Iterating the approximation error

The regularizer is the identity minus the k-th power of the error of a
normalized mollification, so its approximation order is independent of
the number of derivatives we estimate.
-/

noncomputable section
open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace NzLean.HolomorphicConnections.FiberSmoothing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h D M : ℝ} {κ : E → ℝ} {f : E → F} {x y : E}

def remainder (μ : Measure E) (κ : E → ℝ) (f : E → F) : ℕ → E → F
  | 0 => f
  | k+1 => remainder μ κ f k - S μ κ (remainder μ κ f k)

def regularize (μ : Measure E) (κ : E → ℝ) (k : ℕ) (f : E → F) := f - remainder μ κ f k

theorem Kernel.smooth_remainder (hk : Kernel μ h D κ) (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (remainder μ κ f k) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [remainder]; exact ih.sub (hk.smooth_S ih.continuous)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem Kernel.compact_remainder (hk : Kernel μ h D κ) (hc : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (remainder μ κ f k) := by
  induction k with
  | zero => exact hc
  | succ k ih => rw [remainder]; exact ih.sub (hk.compact_S ih)

theorem Kernel.smooth_regularize (hk : Kernel μ h D κ) (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (regularize μ κ k f) :=
  hf.sub (hk.smooth_remainder hf k)

theorem Kernel.fderiv_remainder (hk : Kernel μ h D κ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : ℕ) :
    fderiv ℝ (remainder μ κ f k) = remainder μ κ (fderiv ℝ f) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    have h := hk.smooth_remainder hf k
    have h' := hk.smooth_S h.continuous
    rw [remainder,remainder,fderiv_sub (h.differentiable (by simp) x)
      (h'.differentiable (by simp) x),hk.fderiv_S h (hk.compact_remainder hc k),ih]
    rfl

theorem Kernel.fderiv_regularize (hk : Kernel μ h D κ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : ℕ) :
    fderiv ℝ (regularize μ κ k f) = regularize μ κ k (fderiv ℝ f) := by
  funext x
  unfold regularize
  rw [fderiv_sub (hf.differentiable (by simp) x)
    ((hk.smooth_remainder hf k).differentiable (by simp) x),hk.fderiv_remainder hf hc]
  rfl

section Balls

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ E] [MeasurableSpace E] in
theorem nested (k : ℕ) (hy : y ∈ closedBall x h) :
    closedBall y (k*h) ⊆ closedBall x ((↑(k+1 : ℕ) : ℝ)*h) := by
  intro z hz
  rw [mem_closedBall] at hz hy ⊢
  have eq : (↑(k+1 : ℕ) : ℝ)*h = k*h + h := by push_cast; ring
  rw [eq]
  exact (dist_triangle _ _ _).trans (add_le_add hz hy)

theorem Kernel.remainder_congr (hk : Kernel μ h D κ) {g : E → F} (k : ℕ)
    (he : EqOn f g (closedBall x (k*h))) : remainder μ κ f k x = remainder μ κ g k x := by
  induction k generalizing x with
  | zero =>
    exact he (mem_closedBall_self (by simp))
  | succ k ih =>
    have h (y : E) (hy : y ∈ closedBall x h) :
        remainder μ κ f k y = remainder μ κ g k y := ih (he.mono (nested k hy))
    rw [remainder,remainder,Pi.sub_apply,Pi.sub_apply,h x (mem_closedBall_self hk.pos.le),
      hk.S_congr (fun {y} hy => h y hy)]

theorem Kernel.regularize_congr (hk : Kernel μ h D κ) {g : E → F} (k : ℕ)
    (he : EqOn f g (closedBall x (k*h))) :
    regularize μ κ k f x = regularize μ κ k g x := by
  have hp := hk.pos
  unfold regularize
  rw [Pi.sub_apply,Pi.sub_apply,hk.remainder_congr k he,he (mem_closedBall_self (by positivity))]

end Balls

variable [CompleteSpace F]

theorem Kernel.norm_remainder (hk : Kernel μ h D κ) (hf : ContDiff ℝ ∞ f)
    (hM : 0 ≤ M) (k : ℕ) (hb : ∀ y ∈ closedBall x (k*h), ‖f y‖ ≤ M) :
    ‖remainder μ κ f k x‖ ≤ 2^k * M := by
  induction k generalizing x with
  | zero => simpa only [remainder,pow_zero,one_mul] using hb x (mem_closedBall_self (by simp))
  | succ k ih =>
    have h (y : E) (hy : y ∈ closedBall x h) : ‖remainder μ κ f k y‖ ≤ 2^k * M :=
      ih (fun z hz => hb z (nested k hy hz))
    rw [remainder,Pi.sub_apply,pow_succ',mul_assoc,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h x (mem_closedBall_self hk.pos.le))
      (hk.norm_S (hk.smooth_remainder hf k).continuous (by positivity) h))

theorem Kernel.high_error (hk : Kernel μ h D κ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hM : 0 ≤ M) (k : ℕ)
    (hb : ∀ y ∈ closedBall x (k*h), ‖iteratedFDeriv ℝ k f y‖ ≤ M) :
    ‖remainder μ κ f k x‖ ≤ h^k * M := by
  induction k generalizing F x with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero,remainder,pow_zero,one_mul] using
      hb x (mem_closedBall_self (by simp))
  | succ k ih =>
    have hp := hk.pos
    rw [remainder,Pi.sub_apply,pow_succ',mul_assoc]
    apply hk.first_error (hk.smooth_remainder hf k) (by positivity)
    intro y hy
    rw [hk.fderiv_remainder hf hc]
    apply ih (contDiff_infty_iff_fderiv.mp hf).2 (hc.fderiv ℝ)
    intro z hz
    rw [norm_iteratedFDeriv_fderiv]
    exact hb z (nested k hy hz)

theorem Kernel.gain (hk : Kernel μ h D κ) (hf : ContDiff ℝ ∞ f)
    (hD : 0 ≤ D) (hM : 0 ≤ M) (k : ℕ) (hb : ∀ y ∈ closedBall x (k*h), ‖f y‖ ≤ M) :
    ‖fderiv ℝ (regularize μ κ k f) x‖ ≤ 2^k * (D/h) * M := by
  induction k with
  | zero =>
    have hp := hk.pos
    have eq : regularize μ κ 0 f = 0 := sub_self _
    rw [eq,fderiv_zero,Pi.zero_apply,norm_zero]
    positivity
  | succ k ih =>
    have hp := hk.pos
    have he : regularize μ κ (k+1) f =
        regularize μ κ k f + S μ κ (remainder μ κ f k) := by
      rw [regularize,regularize,remainder]
      abel
    have hs := hk.smooth_remainder hf k
    rw [he,fderiv_add ((hk.smooth_regularize hf k).differentiable (by simp) x)
      ((hk.smooth_S hs.continuous).differentiable (by simp) x)]
    have br (y : E) (hy : y ∈ closedBall x h) : ‖remainder μ κ f k y‖ ≤ 2^k * M :=
      hk.norm_remainder hf hM k (fun z hz => hb z (nested k hy hz))
    have h₁ := ih (fun z hz => hb z (nested k (mem_closedBall_self hp.le) hz))
    have h₂ := hk.norm_fderiv_S hs.continuous (by positivity) br
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq (by rw [pow_succ]; ring)))

theorem Kernel.regularize_error (hk : Kernel μ h D κ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hM : 0 ≤ M) (k j : ℕ)
    (hb : ∀ y ∈ closedBall x (k*h), ‖iteratedFDeriv ℝ (k+j) f y‖ ≤ M) :
    ‖iteratedFDeriv ℝ j (f - regularize μ κ k f) x‖ ≤ h^k * M := by
  have eq : f - regularize μ κ k f = remainder μ κ f k := by
    rw [regularize,sub_sub_cancel]
  rw [eq]
  clear eq
  induction j generalizing F with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact hk.high_error hf hc hM k hb
  | succ j ih =>
    rw [← norm_iteratedFDeriv_fderiv,hk.fderiv_remainder hf hc]
    apply ih (contDiff_infty_iff_fderiv.mp hf).2 (hc.fderiv ℝ)
    intro y hy
    rw [norm_iteratedFDeriv_fderiv]
    exact hb y hy

theorem Kernel.regularize_gain (hk : Kernel μ h D κ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hD : 0 ≤ D) (hM : 0 ≤ M) (k j : ℕ)
    (hb : ∀ y ∈ closedBall x (k*h), ‖iteratedFDeriv ℝ j f y‖ ≤ M) :
    ‖iteratedFDeriv ℝ (j+1) (regularize μ κ k f) x‖ ≤ 2^k * (D/h) * M := by
  induction j generalizing F with
  | zero =>
    rw [zero_add,norm_iteratedFDeriv_one]
    exact hk.gain hf hD hM k (fun y hy => by
      simpa only [norm_iteratedFDeriv_zero] using hb y hy)
  | succ j ih =>
    rw [← norm_iteratedFDeriv_fderiv,hk.fderiv_regularize hf hc]
    apply ih (contDiff_infty_iff_fderiv.mp hf).2 (hc.fderiv ℝ)
    intro y hy
    rw [norm_iteratedFDeriv_fderiv]
    exact hb y hy

theorem Kernel.regularize_bound (hk : Kernel μ h D κ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hM : 0 ≤ M) (k j : ℕ)
    (hb : ∀ y ∈ closedBall x (k*h), ‖iteratedFDeriv ℝ j f y‖ ≤ M) :
    ‖iteratedFDeriv ℝ j (regularize μ κ k f) x‖ ≤ (1+2^k) * M := by
  induction j generalizing F with
  | zero =>
    have hp := hk.pos
    have h' (y : E) (hy : y ∈ closedBall x (k*h)) : ‖f y‖ ≤ M := by
      simpa only [norm_iteratedFDeriv_zero] using hb y hy
    rw [norm_iteratedFDeriv_zero,regularize,Pi.sub_apply,add_mul,one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h' x (mem_closedBall_self (by positivity)))
      (hk.norm_remainder hf hM k h'))
  | succ j ih =>
    rw [← norm_iteratedFDeriv_fderiv,hk.fderiv_regularize hf hc]
    apply ih (contDiff_infty_iff_fderiv.mp hf).2 (hc.fderiv ℝ)
    intro y hy
    rw [norm_iteratedFDeriv_fderiv]
    exact hb y hy

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem Kernel.regularize_comp (hk : Kernel μ h D κ) (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (L : F →L[ℝ] G) :
    regularize μ κ k (L ∘ f) = L ∘ regularize μ κ k f := by
  have he : remainder μ κ (L ∘ f) k = L ∘ remainder μ κ f k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [remainder,remainder,ih,hk.S_comp (hk.smooth_remainder hf k).continuous]
      funext y
      exact (map_sub L _ _).symm
  unfold regularize
  rw [he]
  funext y
  exact (map_sub L _ _).symm

omit [CompleteSpace F] in
theorem Kernel.regularize_add (hk : Kernel μ h D κ) (hf : ContDiff ℝ ∞ f)
    {g : E → F} (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    regularize μ κ k (f+g) = regularize μ κ k f + regularize μ κ k g := by
  have he : remainder μ κ (f+g) k = remainder μ κ f k + remainder μ κ g k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [remainder,remainder,remainder,ih,hk.S_add (hk.smooth_remainder hf k).continuous
        (hk.smooth_remainder hg k).continuous]
      abel
  unfold regularize
  rw [he]
  abel


end NzLean.HolomorphicConnections.FiberSmoothing
