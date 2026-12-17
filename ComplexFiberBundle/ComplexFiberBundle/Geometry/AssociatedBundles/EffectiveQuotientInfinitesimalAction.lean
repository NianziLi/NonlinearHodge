import ComplexFiberBundle.Geometry.AssociatedBundles.FiniteOrbitDifferentialTest
import ComplexFiberBundle.Geometry.AssociatedBundles.ActionKernelCosetCoordinates
import ComplexFiberBundle.Geometry.AssociatedBundles.HolomorphicActionQuotientAtlas
import ComplexFiberBundle.Geometry.AssociatedBundles.QuotientBundleChartCompatibility
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Li–Sheng, arXiv 2602.13838v3, Holomorphic connections, Corollary 3.2,
source line 1106. This module proves the effective reduction used there.

The infinitesimal action takes values in global holomorphic tangent
sections expressed in centered coordinates. The finite orbit differential
test and the subgroup charts identify its kernel with the velocities of
curves in the ineffective subgroup. The quotient atlas gives the descended
action and the surjective quotient differential.

The principal bundle is presented by equivariant local trivializations.
The holomorphy condition is imposed only on the transition functions on
open overlaps. The associated spaces are diagonal orbit quotients with
the quotient topology. We verify the coordinate derivatives of both
actual comparison maps, including their expressions on different charts.
-/

noncomputable section

open Filter Set Metric
open scoped Manifold Topology

namespace NzLean.HolomorphicConnections

open OrbitTest ReductionCharts

namespace EffectiveReduction

section ParameterDifferentiation

variable {X Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

private theorem circleBound [CompleteSpace Z] {f : ℂ → Z} {r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (closedBall (0 : ℂ) r))
    (hb : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ M) :
    ‖deriv f 0‖ ≤ M / r := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
  all_goals
    first
    | assumption
    | exact ⟨hd.mono ball_subset_closedBall,
        hd.continuousOn.mono
          (closure_minimal ball_subset_closedBall isClosed_closedBall)⟩

private theorem meanEstimate {f : X → Z} {s : Set X} {M : ℝ}
    (hs : letI := NormedSpace.restrictScalars ℝ ℂ X; Convex ℝ s)
    (hd : ∀ x ∈ s, DifferentiableAt ℂ f x)
    (hb : ∀ x ∈ s, ‖fderiv ℂ f x‖ ≤ M)
    {u v : X} (hu : u ∈ s) (hv : v ∈ s) :
    ‖f u - f v‖ ≤ M * ‖u - v‖ := by
  letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
  letI : NormedSpace ℝ Z := NormedSpace.restrictScalars ℝ ℂ Z
  letI : IsScalarTower ℝ ℂ X := by
    constructor
    intro a b x
    rw [Algebra.smul_def a b]
    exact mul_smul (algebraMap ℝ ℂ a) b x
  letI : IsScalarTower ℝ ℂ Z := by
    constructor
    intro a b z
    rw [Algebra.smul_def a b]
    exact mul_smul (algebraMap ℝ ℂ a) b z
  have hc : Convex ℝ s := hs
  exact hc.norm_image_sub_le_of_norm_fderiv_le hd hb hv hu

variable [CompleteSpace Z]

/-- Cauchy's estimate on complex lines bounds the derivative and the
oscillation of a map on a smaller concentric ball. -/
private theorem ballEstimate {f : X → Z} {x : X} {r M : ℝ}
    (hr : 0 < r) (hm : 0 ≤ M)
    (hd : ∀ y ∈ ball x (2 * r), DifferentiableAt ℂ f y)
    (hb : ∀ y ∈ ball x (2 * r), ‖f y‖ ≤ M) :
    (∀ y ∈ ball x r, ‖fderiv ℂ f y‖ ≤ M / r) ∧
    ∀ u ∈ ball x r, ∀ v ∈ ball x r, ‖f u - f v‖ ≤ M / r * ‖u - v‖ := by
  have sub : ball x r ⊆ ball x (2 * r) := ball_subset_ball (by linarith)
  have dd (y : X) (hy : y ∈ ball x r) := hd y (sub hy)
  have bound (y : X) (hy : y ∈ ball x r) : ‖fderiv ℂ f y‖ ≤ M / r := by
    apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hm hr.le)
    intro v
    by_cases hv : v = 0
    · simp [hv]
    have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let R := r / ‖v‖
    have hR : 0 < R := div_pos hr hp
    let L : ℂ → X := fun z => y + z • v
    have inside (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) :
        L z ∈ ball x (2 * r) := by
      have hzn : ‖z‖ ≤ R := by
        simpa only [mem_closedBall, dist_zero_right] using hz
      have hmul : ‖z‖ * ‖v‖ ≤ r := (le_div_iff₀ hp).mp hzn
      apply mem_ball.mpr
      calc
        dist (L z) x ≤ dist (L z) y + dist y x := dist_triangle _ _ _
        _ = ‖z‖ * ‖v‖ + dist y x := by
          simp only [L, dist_eq_norm, add_sub_cancel_left, norm_smul]
        _ < 2 * r := by linarith only [hmul, mem_ball.mp hy]
    have dl (z : ℂ) : HasDerivAt L v z := by
      simpa only [L, one_smul] using
        (((hasDerivAt_id' z).smul_const v).const_add y)
    have dc (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) :
        HasDerivAt (f ∘ L) (fderiv ℂ f (L z) v) z :=
      (hd _ (inside z hz)).hasFDerivAt.comp_hasDerivAt z (dl z)
    have dc0 : HasDerivAt (f ∘ L) (fderiv ℂ f y v) 0 := by
      simpa only [L, zero_smul, add_zero] using dc 0 (mem_closedBall_self hR.le)
    have disk : DifferentiableOn ℂ (f ∘ L) (closedBall (0 : ℂ) R) :=
      fun z hz => (dc z hz).differentiableAt.differentiableWithinAt
    have lim := circleBound hR disk (fun z hz =>
      hb _ (inside z (mem_closedBall.mpr (mem_sphere.mp hz).le)))
    rw [dc0.deriv] at lim
    refine lim.trans ((div_le_iff₀ hR).mpr ?_)
    have hmul : R * ‖v‖ = r := div_mul_cancel₀ _ hp.ne'
    rw [mul_assoc, mul_comm ‖v‖ R, hmul, div_mul_cancel₀ _ hr.ne']
  refine ⟨bound, ?_⟩
  intro u hu v hv
  letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
  exact meanEstimate (convex_ball x r) dd bound hu hv

/-- Applying the estimate to differences of translates gives a uniform
quadratic remainder bound. -/
private theorem linearError {f : X → Z} {x y : X} {r M : ℝ}
    (hr : 0 < r) (hm : 0 ≤ M)
    (hd : ∀ z ∈ ball x (2 * (2 * r)), DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ ball x (2 * (2 * r)), ‖f z‖ ≤ M)
    (hy : y ∈ ball x r) :
    ‖f y - f x - fderiv ℂ f x (y - x)‖ ≤
      (M / (2 * r) * ‖y - x‖ / (r / 2)) * ‖y - x‖ := by
  let d := ‖y - x‖
  let C := M / (2 * r)
  have hd0 : 0 ≤ d := norm_nonneg _
  have hdr : d < r := by simpa only [d, mem_ball, dist_eq_norm] using hy
  have hc : 0 ≤ C := div_nonneg hm (by positivity)
  have big : ball x (2 * r) ⊆ ball x (2 * (2 * r)) :=
    ball_subset_ball (by linarith)
  have lip := (ballEstimate (show 0 < 2 * r by positivity) hm hd hb).2
  have inner (z : X) (hz : z ∈ closedBall x d) : z ∈ ball x (2 * r) :=
    mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith))
  have variation (z : X) (hz : z ∈ closedBall x d) :
      ‖fderiv ℂ f z - fderiv ℂ f x‖ ≤ C * d / (r / 2) := by
    have hzx : ‖z - x‖ ≤ d := by
      simpa only [mem_closedBall, dist_eq_norm] using hz
    let k : X → Z := fun w => f (z - x + w) - f w
    have incl : ball x (2 * (r / 2)) ⊆ ball x (2 * r) :=
      ball_subset_ball (by linarith)
    have shifted (w : X) (hw : w ∈ ball x (2 * (r / 2))) :
        z - x + w ∈ ball x (2 * r) := by
      apply mem_ball.mpr
      calc
        dist (z - x + w) x ≤ dist (z - x + w) w + dist w x := dist_triangle _ _ _
        _ = ‖z - x‖ + dist w x := by rw [dist_eq_norm, add_sub_cancel_right]
        _ < 2 * r := by linarith only [hzx, hdr, mem_ball.mp hw]
    have dk (w : X) (hw : w ∈ ball x (2 * (r / 2))) :
        HasFDerivAt k (fderiv ℂ f (z - x + w) - fderiv ℂ f w) w := by
      have dt : HasFDerivAt (fun u : X => z - x + u)
          (ContinuousLinearMap.id ℂ X) w :=
        (hasFDerivAt_id (𝕜 := ℂ) w).const_add (z - x)
      have ds : HasFDerivAt (fun u : X => f (z - x + u))
          (fderiv ℂ f (z - x + w)) w := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
          (hd _ (big (shifted w hw))).hasFDerivAt.comp w dt
      exact ds.sub (hd w (big (incl hw))).hasFDerivAt
    have bk (w : X) (hw : w ∈ ball x (2 * (r / 2))) : ‖k w‖ ≤ C * d := by
      calc
        ‖k w‖ ≤ C * ‖z - x + w - w‖ := lip _ (shifted w hw) w (incl hw)
        _ = C * ‖z - x‖ := by rw [add_sub_cancel_right]
        _ ≤ C * d := mul_le_mul_of_nonneg_left hzx hc
    have bdk := (ballEstimate (x := x) (f := k) (half_pos hr)
      (mul_nonneg hc hd0) (fun w hw => (dk w hw).differentiableAt) bk).1
      x (mem_ball_self (half_pos hr))
    rw [(dk x (mem_ball_self (by positivity))).fderiv, sub_add_cancel] at bdk
    exact bdk
  let k : X → Z := fun z => f z - fderiv ℂ f x z
  have dk (z : X) (hz : z ∈ closedBall x d) :
      HasFDerivAt k (fderiv ℂ f z - fderiv ℂ f x) z :=
    (hd _ (big (inner z hz))).hasFDerivAt.sub (fderiv ℂ f x).hasFDerivAt
  have db (z : X) (hz : z ∈ closedBall x d) :
      ‖fderiv ℂ k z‖ ≤ C * d / (r / 2) := by
    rw [(dk z hz).fderiv]
    exact variation z hz
  have hx : x ∈ closedBall x d := mem_closedBall_self hd0
  have hy' : y ∈ closedBall x d := mem_closedBall.mpr (dist_eq_norm y x).le
  have dh (z : X) (hz : z ∈ closedBall x d) := (dk z hz).differentiableAt
  have estimate : ‖k y - k x‖ ≤ C * d / (r / 2) * ‖y - x‖ := by
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
    exact meanEstimate (convex_closedBall x d) dh db hy' hx
  have eq : k y - k x = f y - f x - fderiv ℂ f x (y - x) := by
    unfold k
    rw [map_sub]
    abel
  rw [eq] at estimate
  exact estimate

/-- A bounded pointwise limit of holomorphic maps on a common ball is
complex differentiable at the center. Compactness supplies a convergent
subsequence of derivatives, and the uniform remainder passes to the limit. -/
private theorem boundedLimit [FiniteDimensional ℂ X] [FiniteDimensional ℂ Z]
    {f : ℕ → X → Z} {g : X → Z} {x : X} {r M : ℝ}
    (hr : 0 < r) (hm : 0 ≤ M)
    (hd : ∀ n, ∀ y ∈ ball x (2 * (2 * r)), DifferentiableAt ℂ (f n) y)
    (hb : ∀ n, ∀ y ∈ ball x (2 * (2 * r)), ‖f n y‖ ≤ M)
    (ht : ∀ y ∈ ball x (2 * (2 * r)), Tendsto (fun n => f n y) atTop (𝓝 (g y))) :
    DifferentiableAt ℂ g x := by
  let D : ℕ → X →L[ℂ] Z := fun n => fderiv ℂ (f n) x
  letI : ProperSpace (X →L[ℂ] Z) := FiniteDimensional.proper ℂ _
  have db (n : ℕ) : D n ∈ closedBall (0 : X →L[ℂ] Z) (M / (2 * r)) := by
    simpa only [D, mem_closedBall, dist_zero_right] using
      (ballEstimate (show 0 < 2 * r by positivity) hm (hd n) (hb n)).1
        x (mem_ball_self (by positivity))
  obtain ⟨A, _, u, hu, hA⟩ :=
    (isCompact_closedBall (0 : X →L[ℂ] Z) (M / (2 * r))).tendsto_subseq db
  have incl : ball x r ⊆ ball x (2 * (2 * r)) := ball_subset_ball (by linarith)
  have estimate (y : X) (hy : y ∈ ball x r) :
      ‖g y - g x - A (y - x)‖ ≤
        (M / (2 * r) * ‖y - x‖ / (r / 2)) * ‖y - x‖ := by
    have ty := (ht y (incl hy)).comp hu.tendsto_atTop
    have tx := (ht x (incl (mem_ball_self hr))).comp hu.tendsto_atTop
    have ec : Continuous (fun L : X →L[ℂ] Z => L (y - x)) := by fun_prop
    have ta := (ec.tendsto A).comp hA
    exact le_of_tendsto ((ty.sub tx).sub ta).norm
      (Eventually.of_forall fun n => linearError hr hm (hd (u n)) (hb (u n)) hy)
  have small (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ y in 𝓝 x, ‖g y - g x - A (y - x)‖ ≤ ε * ‖y - x‖ := by
    have hc : Continuous (fun y : X => M / (2 * r) * ‖y - x‖ / (r / 2)) := by
      fun_prop
    have tc : Tendsto (fun y : X => M / (2 * r) * ‖y - x‖ / (r / 2))
        (𝓝 x) (𝓝 0) := by
      simpa only [sub_self, norm_zero, mul_zero, zero_div] using hc.tendsto x
    have hsmall : ∀ᶠ y in 𝓝 x, M / (2 * r) * ‖y - x‖ / (r / 2) < ε :=
      tc (Iio_mem_nhds hε)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr : x ∈ ball x r),
      hsmall] with y hy h
    exact (estimate y hy).trans (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))
  have dg : HasFDerivAt g A x := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    exact small ε hε
  exact dg.differentiableAt

/-- Differentiating in the first complex parameter preserves holomorphy
in the remaining variables. -/
private theorem parameterDerivative [FiniteDimensional ℂ X] [FiniteDimensional ℂ Z]
    {f : ℂ × X → Z} {x : X}
    (h : ∀ᶠ p in 𝓝 ((0 : ℂ), x), DifferentiableAt ℂ f p) :
    DifferentiableAt ℂ (fun y => deriv (fun t : ℂ => f (t,y)) 0) x := by
  let a := ((0 : ℂ), x)
  let M := ‖f a‖ + 1
  have hm : 0 ≤ M := by unfold M; positivity
  have hm' : ‖f a‖ < M := by unfold M; linarith
  have hd0 : {p : ℂ × X | DifferentiableAt ℂ f p} ∈ 𝓝 a := h
  have hc : ContinuousAt f a :=
    (show DifferentiableAt ℂ f a from mem_of_mem_nhds hd0).continuousAt
  have hlt : {p : ℂ × X | ‖f p‖ < M} ∈ 𝓝 a :=
    hc.norm (Iio_mem_nhds hm')
  have near : {p | DifferentiableAt ℂ f p ∧ ‖f p‖ < M} ∈ 𝓝 a :=
    inter_mem hd0 hlt
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp near
  let r := R / 8
  let b := 2 * (2 * r)
  have hr : 0 < r := by unfold r; positivity
  have hb : 0 < b := by unfold b; positivity
  have sub : ball a (2 * b) ⊆ ball a R :=
    ball_subset_ball (by unfold b r; linarith)
  have diff (p : ℂ × X) (hp : p ∈ ball a (2 * b)) : DifferentiableAt ℂ f p :=
    (hsub (sub hp)).1
  have bound (p : ℂ × X) (hp : p ∈ ball a (2 * b)) : ‖f p‖ ≤ M :=
    (hsub (sub hp)).2.le
  have lip := (ballEstimate hb hm diff bound).2
  have inc : ball a b ⊆ ball a (2 * b) := ball_subset_ball (by linarith)
  have pair (t : ℂ) (ht : ‖t‖ < b) (y : X) (hy : y ∈ ball x b) :
      (t,y) ∈ ball a b := by
    change max (dist t (0 : ℂ)) (dist y x) < b
    rw [dist_zero_right]
    exact max_lt_iff.mpr ⟨ht, mem_ball.mp hy⟩
  have hzero : ‖(0 : ℂ)‖ < b := by simpa using hb
  let e : ℕ → ℝ := fun n => min (b / 2) (1 / ((n : ℝ) + 1))
  let t : ℕ → ℂ := fun n => (e n : ℂ)
  have ep (n : ℕ) : 0 < e n := lt_min (half_pos hb) (by positivity)
  have nt (n : ℕ) : ‖t n‖ = e n := by
    simp [t, Real.norm_eq_abs, abs_of_pos (ep n)]
  have tn (n : ℕ) : t n ≠ 0 := norm_pos_iff.mp (by rw [nt]; exact ep n)
  have tb (n : ℕ) : ‖t n‖ < b := by
    rw [nt]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hb)
  have tt : Tendsto t atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => tn n⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ev : {n : ℕ | (1 : ℝ) / ((n : ℝ) + 1) < ε} ∈ (atTop : Filter ℕ) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (Iio_mem_nhds hε)
    filter_upwards [ev] with n hn
    change (1 : ℝ) / ((n : ℝ) + 1) < ε at hn
    rw [dist_zero_right, nt]
    exact lt_of_le_of_lt (min_le_right _ _) hn
  let g : ℕ → X → Z := fun n y => (t n)⁻¹ • (f (t n,y) - f (0,y))
  have slice (u : ℂ) (hu : ‖u‖ < b) (y : X) (hy : y ∈ ball x b) :
      DifferentiableAt ℂ (fun z => f (u,z)) y := by
    let inclusion : X → ℂ × X := fun z => (u,z)
    have df : DifferentiableAt ℂ f (inclusion y) := diff _ (inc (pair u hu y hy))
    have di : DifferentiableAt ℂ inclusion y := by unfold inclusion; fun_prop
    exact df.comp y di
  apply boundedLimit (f := g) (r := r) (M := M / b) hr (div_nonneg hm hb.le)
  · intro n y hy
    exact ((slice (t n) (tb n) y hy).sub (slice 0 hzero y hy)).const_smul (t n)⁻¹
  · intro n y hy
    have h1 := lip _ (pair (t n) (tb n) y hy) _ (pair 0 hzero y hy)
    have h2 : ‖(t n,y) - ((0 : ℂ),y)‖ = ‖t n‖ := by
      rw [← dist_eq_norm]
      change max (dist (t n) 0) (dist y y) = ‖t n‖
      rw [dist_zero_right, dist_self, max_eq_left (norm_nonneg _)]
    rw [h2] at h1
    change ‖(t n)⁻¹ • (f (t n,y) - f (0,y))‖ ≤ M / b
    rw [norm_smul, norm_inv]
    have hp := norm_pos_iff.mpr (tn n)
    calc
      _ ≤ ‖t n‖⁻¹ * (M / b * ‖t n‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = M / b := by rw [mul_left_comm, inv_mul_cancel₀ hp.ne', mul_one]
  · intro y hy
    let line : ℂ → ℂ × X := fun u => (u,y)
    have df : DifferentiableAt ℂ f (line 0) := diff _ (inc (pair 0 hzero y hy))
    have dl : DifferentiableAt ℂ line 0 := by unfold line; fun_prop
    have du : DifferentiableAt ℂ (fun u : ℂ => f (u,y)) 0 := df.comp 0 dl
    simpa only [g, Function.comp_def, zero_add, add_zero] using
      (hasDerivAt_iff_tendsto_slope_zero.mp du.hasDerivAt).comp tt

end ParameterDifferentiation

section Fields

/-- H⁰(Y,TY) in centered charts. The last equation is the Jacobian
transformation law for tangent components at every point of an overlap. -/
def holomorphicFields (V Y : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace Y] [ChartedSpace V Y] : Submodule ℂ (Y → V) where
  carrier := {s | ∃ w : Y → V → V,
    (∀ a, w a 0 = s a) ∧
    (∀ a, ∀ᶠ z in 𝓝 (0 : V), DifferentiableAt ℂ (w a) z) ∧
    ∀ a b y : Y, y ∈ (chartAt V a).source → y ∈ (chartAt V b).source →
      w b (coord V b y) =
        fderiv ℂ (fun z => coord V b (uncoord V a z)) (coord V a y)
          (w a (coord V a y))}
  zero_mem' := by
    refine ⟨fun _ _ => 0, fun _ => rfl, ?_, ?_⟩
    · intro a
      exact Eventually.of_forall fun z => by fun_prop
    · intro a b y ha hb
      simp
  add_mem' := by
    rintro s t ⟨u, u0, du, cu⟩ ⟨v, v0, dv, cv⟩
    refine ⟨fun a z => u a z + v a z, ?_, ?_, ?_⟩
    · intro a
      change u a 0 + v a 0 = s a + t a
      rw [u0, v0]
    · intro a
      filter_upwards [du a, dv a] with z hu hv
      exact hu.add hv
    · intro a b y ha hb
      simp only [cu a b y ha hb, cv a b y ha hb, map_add]
  smul_mem' := by
    rintro c s ⟨u, u0, du, cu⟩
    refine ⟨fun a z => c • u a z, ?_, ?_, ?_⟩
    · intro a
      change c • u a 0 = c • s a
      rw [u0]
    · intro a
      filter_upwards [du a] with z hz
      exact hz.const_smul c
    · intro a b y ha hb
      simp only [cu a b y ha hb, map_smul]

private theorem decodeCoord {V Y : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [TopologicalSpace Y] [ChartedSpace V Y] {a y : Y}
    (hy : y ∈ (chartAt V a).source) : uncoord V a (coord V a y) = y := by
  change (chartAt V a).symm (chartAt V a y - chartAt V a a + chartAt V a a) = y
  rw [sub_add_cancel]
  exact (chartAt V a).left_inv hy

private theorem changeDifferentiable {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℂ, V) 1 Y]
    {a b y : Y} (ha : y ∈ (chartAt V a).source) (hb : y ∈ (chartAt V b).source) :
    DifferentiableAt ℂ (fun z => coord V b (uncoord V a z)) (coord V a y) := by
  have ds : MDifferentiableAt 𝓘(ℂ, V) 𝓘(ℂ, V)
      (chartAt V a).symm (chartAt V a y) := by
    have hs : ContMDiffOn 𝓘(ℂ, V) 𝓘(ℂ, V) 1
        (chartAt V a).symm (chartAt V a).target := by
      apply contMDiffOn_chart_symm
    have cs : ContMDiffAt 𝓘(ℂ, V) 𝓘(ℂ, V) 1
        (chartAt V a).symm (chartAt V a y) :=
      hs.contMDiffAt ((chartAt V a).open_target.mem_nhds
        ((chartAt V a).map_source ha))
    exact cs.mdifferentiableAt (by simp)
  have dt : MDifferentiableAt 𝓘(ℂ, V) 𝓘(ℂ, V)
      (chartAt V b) ((chartAt V a).symm (chartAt V a y)) := by
    rw [(chartAt V a).left_inv ha]
    have ht : ContMDiffOn 𝓘(ℂ, V) 𝓘(ℂ, V) 1
        (chartAt V b) (chartAt V b).source := by
      apply contMDiffOn_chart
    have cb : ContMDiffAt 𝓘(ℂ, V) 𝓘(ℂ, V) 1 (chartAt V b) y :=
      ht.contMDiffAt ((chartAt V b).open_source.mem_nhds hb)
    exact cb.mdifferentiableAt (by simp)
  let shift : V → V := fun z => z + chartAt V a a
  have dc : DifferentiableAt ℂ ((chartAt V b) ∘ (chartAt V a).symm)
      (shift (coord V a y)) := by
    unfold shift coord
    rw [sub_add_cancel]
    exact mdifferentiableAt_iff_differentiableAt.mp (dt.comp _ ds)
  have ds' : DifferentiableAt ℂ shift (coord V a y) := by unfold shift; fun_prop
  exact (dc.comp (coord V a y) ds').sub_const (chartAt V b b)

variable {E V G Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [IsManifold 𝓘(ℂ, E) 1 G]
  [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℂ, V) 1 Y]
  [MulAction G Y]

private theorem centralDerivative
    (hG : HolomorphicPair E E E (fun (g h : G) => g * h) ∧
      ChartDiff E E (fun g : G => g⁻¹))
    (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y))
    (ξ : E) (y : Y) :
    HasDerivAt (fun t : ℂ => coord V y (uncoord E (1 : G) (t • ξ) • y))
      (rho E V G Y ξ y) 0 := by
  obtain ⟨hexp, _, _⟩ :=
    finiteOrbitDifferentialTest (E := E) (V := V) (G := G) (Y := Y) hG ha
  obtain ⟨U, hU, h0, d⟩ := ha.2 (1 : G) y
  let inclusion : E → E × V := fun u => (u, 0)
  have ds : DifferentiableAt ℂ inclusion 0 := by unfold inclusion; fun_prop
  have dj := d.differentiableAt (hU.mem_nhds (show inclusion 0 ∈ U from h0))
  have df : DifferentiableAt ℂ (localMap E V (fun g : G => g • y) 1) (0 : E) := by
    change DifferentiableAt ℂ
      (fun u : E => coord V ((1 : G) • y) (uncoord E (1 : G) u • y)) (0 : E)
    simpa only [jointCoords, inclusion, Function.comp_def,
      uncoord_zero, one_smul] using dj.comp (0 : E) ds
  let line : ℂ → E := fun t => t • ξ
  have dl : HasDerivAt line ξ 0 := by
    simpa only [line, one_smul] using (hasDerivAt_id' (0 : ℂ)).smul_const ξ
  have df' : DifferentiableAt ℂ (localMap E V (fun g : G => g • y) 1)
      (line 0) := by simpa only [line, zero_smul] using df
  rw [((hexp ξ).2 y).2]
  change HasDerivAt (fun t : ℂ => coord V y (uncoord E (1 : G) (t • ξ) • y))
    (fderiv ℂ (localMap E V (fun g : G => g • y) 1) 0 ξ) 0
  simpa only [Function.comp_def, localMap, line, zero_smul, one_smul] using
    df'.hasFDerivAt.comp_hasDerivAt 0 dl

/-- The orbit differential takes values in holomorphic sections. A complex
chart line through the identity has the same tangent as the exponential. -/
theorem liftAction
    (hG : HolomorphicPair E E E (fun (g h : G) => g * h) ∧
      ChartDiff E E (fun g : G => g⁻¹))
    (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y)) :
    ∃ R : E →ₗ[ℂ] ↥(holomorphicFields V Y),
      (∀ ξ, (R ξ).val = rho E V G Y ξ) ∧
      R.ker = (rho E V G Y).ker ∧
      ∀ ξ : E, ∀ y : Y, HasDerivAt
        (fun t : ℂ => coord V y (uncoord E (1 : G) (t • ξ) • y))
        ((R ξ).val y) 0 := by
  have center := centralDerivative (E := E) (V := V) (G := G) (Y := Y) hG ha
  have good (ξ : E) : rho E V G Y ξ ∈ holomorphicFields V Y := by
    letI : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
    let γ : Y → ℂ → Y := fun y t => uncoord E (1 : G) (t • ξ) • y
    let L : Y → Y → ℂ → V := fun a y t => coord V a (γ y t)
    let w : Y → V → V := fun a z => deriv (L a (uncoord V a z)) 0
    have tg (y : Y) : Tendsto (γ y) (𝓝 0) (𝓝 y) := by
      have ht : Tendsto (fun t : ℂ => t • ξ) (𝓝 0) (𝓝 (0 : E)) := by
        simpa only [zero_smul] using
          (show Continuous (fun t : ℂ => t • ξ) by fun_prop).tendsto 0
      have ci : Continuous (fun g : G => (g,y)) :=
        continuous_id.prodMk continuous_const
      have cc : Continuous (fun g : G => g • y) := ha.1.comp ci
      have tc : Tendsto (fun g : G => g • y) (𝓝 1) (𝓝 y) := by
        simpa only [one_smul] using cc.tendsto 1
      exact tc.comp ((uncoord_tendsto E (1 : G)).comp ht)
    have move (a b y : Y) (h1 : y ∈ (chartAt V a).source)
        (h2 : y ∈ (chartAt V b).source) {v : V} (dv : HasDerivAt (L a y) v 0) :
        HasDerivAt (L b y)
          (fderiv ℂ (fun z => coord V b (uncoord V a z)) (coord V a y) v) 0 := by
      let T : V → V := fun z => coord V b (uncoord V a z)
      have h0 : L a y 0 = coord V a y := by
        simp only [L, γ, zero_smul, uncoord_zero, one_smul]
      have dt : HasFDerivAt T (fderiv ℂ T (coord V a y)) (L a y 0) := by
        rw [h0]
        exact (changeDifferentiable h1 h2).hasFDerivAt
      have near : ∀ᶠ t in 𝓝 (0 : ℂ), γ y t ∈ (chartAt V a).source :=
        (tg y) ((chartAt V a).open_source.mem_nhds h1)
      have eq : L b y =ᶠ[𝓝 (0 : ℂ)] T ∘ L a y := by
        filter_upwards [near] with t ht
        change coord V b (γ y t) = coord V b (uncoord V a (coord V a (γ y t)))
        rw [decodeCoord ht]
      exact (dt.comp_hasDerivAt 0 dv).congr_of_eventuallyEq eq
    have atPoint (a y : Y) (hy : y ∈ (chartAt V a).source) :
        w a (coord V a y) = deriv (L a y) 0 := by
      unfold w
      rw [decodeCoord hy]
    refine ⟨w, ?_, ?_, ?_⟩
    · intro a
      change deriv (L a (uncoord V a 0)) 0 = rho E V G Y ξ a
      rw [uncoord_zero]
      exact (center ξ a).deriv
    · intro a
      obtain ⟨U, hU, h0, d⟩ := ha.2 (1 : G) a
      let P : ℂ × V → E × V := fun p => (p.1 • ξ, p.2)
      let F : ℂ × V → V := fun p => L a (uncoord V a p.2) p.1
      have cp : Continuous P := by unfold P; fun_prop
      have h00 : ((0 : ℂ), (0 : V)) ∈ P ⁻¹' U := by
        change ((0 : ℂ) • ξ, (0 : V)) ∈ U
        rw [zero_smul]
        exact h0
      have cs : Continuous (fun z : V => ((0 : ℂ), z)) := by fun_prop
      have hn : {z : V | ((0 : ℂ), z) ∈ P ⁻¹' U} ∈ 𝓝 (0 : V) :=
        (cs.tendsto 0) ((hU.preimage cp).mem_nhds h00)
      filter_upwards [hn] with z hz
      apply parameterDerivative (f := F) (x := z)
      have hz' : ((0 : ℂ), z) ∈ P ⁻¹' U := hz
      filter_upwards [(hU.preimage cp).mem_nhds hz'] with p hp
      have dp : DifferentiableAt ℂ P p := by unfold P; fun_prop
      have dj := d.differentiableAt (hU.mem_nhds (show P p ∈ U from hp))
      simpa only [F, L, γ, P, Function.comp_def, jointCoords, one_smul] using
        dj.comp p dp
    · intro a b y h1 h2
      rw [atPoint b y h2, atPoint a y h1]
      have da : DifferentiableAt ℂ (L a y) 0 :=
        (move y a y (mem_chart_source V y) h1 (center ξ y)).differentiableAt
      exact (move a b y h1 h2 da.hasDerivAt).deriv
  let R := (rho E V G Y).codRestrict (holomorphicFields V Y) good
  refine ⟨R, fun _ => rfl, ?_, center⟩
  apply Submodule.ext
  intro ξ
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  exact ⟨fun h => congrArg (fun u : ↥(holomorphicFields V Y) => u.val) h,
    fun h => Subtype.ext h⟩

end Fields

private theorem continuityGerm {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {x : X} {f g : X → Z} (hf : ContinuousAt f x)
    (e : f =ᶠ[𝓝 x] g) : ContinuousAt g x := by
  have hx : f x = g x :=
    mem_of_mem_nhds (show {y | f y = g y} ∈ 𝓝 x from e)
  change Tendsto g (𝓝 x) (𝓝 (g x))
  apply tendsto_def.mpr
  intro T hT
  have hTf : T ∈ 𝓝 (f x) := by rw [hx]; exact hT
  have ht : f ⁻¹' T ∈ 𝓝 x := hf hTf
  filter_upwards [ht, e] with y hy he
  change g y ∈ T
  rw [← he]
  exact hy

section SubgroupCoordinates

/-- Explicit ambient biholomorphic coordinates at each point of the
subgroup. In these coordinates its image is the complex linear slice
with zero first component, equipped with its subspace topology. -/
def SubgroupSlices (E A F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (N : Subgroup G) : Prop :=
  ∀ a ∈ N, ∃ (U : Set G) (D : Set (A × F))
      (u : G → A × F) (v : A × F → G),
    IsOpen U ∧ IsOpen D ∧ a ∈ U ∧ u a = 0 ∧
    (∀ x ∈ U, u x ∈ D ∧ v (u x) = x ∧ ContinuousAt u x ∧
      DifferentiableAt ℂ (fun z : E => u (uncoord E x z)) 0 ∧
      (x ∈ N ↔ (u x).1 = 0)) ∧
    (∀ z ∈ D, v z ∈ U ∧ u (v z) = z ∧ ContinuousAt v z ∧
      DifferentiableAt ℂ (fun w => coord E (v z) (v w)) z)

variable {E G Z : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

private theorem chartContinuous {c : G → Z} {x : G}
    (d : DifferentiableAt ℂ (c ∘ uncoord E x) 0) : ContinuousAt c x := by
  have ca : ContinuousAt (chartAt E x) x :=
    (chartAt E x).continuousOn.continuousAt
      ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
  have ce : ContinuousAt (coord E x) x := by
    change ContinuousAt (fun y : G => chartAt E x y - chartAt E x x) x
    exact ca.sub continuousAt_const
  have zero : coord E x x = 0 := sub_self _
  have cc : ContinuousAt (c ∘ uncoord E x) (coord E x x) := by
    rw [zero]
    exact d.continuousAt
  refine continuityGerm (cc.comp ce) ?_
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
  exact congrArg c (decodeCoord hy)

private theorem leftTranslation
    (hm : HolomorphicPair E E E (fun (a b : G) => a * b))
    (a : G) : ChartDiff E E (fun x : G => a * x) := by
  have ci : Continuous (fun x : G => (a,x)) := continuous_const.prodMk continuous_id
  refine ⟨hm.1.comp ci, ?_⟩
  intro x
  obtain ⟨U,hU,h0,hd⟩ := hm.2 a x
  let inc : E → E × E := fun z => (0,z)
  have di : DifferentiableAt ℂ inc 0 := by unfold inc; fun_prop
  have dm := hd.differentiableAt (hU.mem_nhds (show inc 0 ∈ U from h0))
  change DifferentiableAt ℂ (fun z : E => coord E (a * x) (a * uncoord E x z)) 0
  simpa only [inc, jointCoords, Function.comp_def, uncoord_zero] using
    dm.comp (0 : E) di

private theorem chartPrecompose {f : G → G} {c : G → Z} {x : G}
    (hf : ChartDiff E E f)
    (dc : DifferentiableAt ℂ (c ∘ uncoord E (f x)) 0) :
    DifferentiableAt ℂ ((c ∘ f) ∘ uncoord E x) 0 := by
  have h0 : localMap E E f x 0 = 0 := by
    change coord E (f x) (f (uncoord E x 0)) = 0
    rw [uncoord_zero]
    exact sub_self _
  have dc' : DifferentiableAt ℂ (c ∘ uncoord E (f x)) (localMap E E f x 0) := by
    rw [h0]
    exact dc
  have near : ∀ᶠ u in 𝓝 (0 : E), f (uncoord E x u) ∈ (chartAt E (f x)).source :=
    ((hf.1.tendsto x).comp (uncoord_tendsto E x))
      ((chartAt E (f x)).open_source.mem_nhds (mem_chart_source E (f x)))
  have eq : (c ∘ f) ∘ uncoord E x =ᶠ[𝓝 (0 : E)]
      (c ∘ uncoord E (f x)) ∘ localMap E E f x := by
    filter_upwards [near] with u hu
    exact congrArg c (decodeCoord hu).symm
  exact ((dc'.comp (0 : E) (hf.2 x)).hasFDerivAt.congr_of_eventuallyEq eq).differentiableAt

private theorem chartPostcompose {f : G → G} {j : Z → G} {z : Z}
    (hf : ChartDiff E E f) (hj : ContinuousAt j z)
    (dj : DifferentiableAt ℂ (coord E (j z) ∘ j) z) :
    DifferentiableAt ℂ (coord E ((f ∘ j) z) ∘ (f ∘ j)) z := by
  have zero : (coord E (j z) ∘ j) z = 0 := sub_self _
  have df : DifferentiableAt ℂ (localMap E E f (j z)) ((coord E (j z) ∘ j) z) := by
    rw [zero]
    exact hf.2 _
  have near : ∀ᶠ w in 𝓝 z, j w ∈ (chartAt E (j z)).source :=
    hj ((chartAt E (j z)).open_source.mem_nhds (mem_chart_source E (j z)))
  have eq : coord E ((f ∘ j) z) ∘ (f ∘ j) =ᶠ[𝓝 z]
      localMap E E f (j z) ∘ (coord E (j z) ∘ j) := by
    filter_upwards [near] with w hw
    change coord E (f (j z)) (f (j w)) =
      coord E (f (j z)) (f (uncoord E (j z) (coord E (j z) (j w))))
    rw [decodeCoord hw]
  exact ((df.comp z dj).hasFDerivAt.congr_of_eventuallyEq eq).differentiableAt

/-- Translate the identity chart by subgroup elements. Both differentiability
statements are for the actual ambient maps. The normal form at the identity
then gives the zero slice in every translated chart. -/
theorem translatedSlices {A F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {N : Subgroup G} {t : ℝ} {W : Set G} {c : G → A × F} {j : A × F → G}
    (hm : HolomorphicPair E E E (fun (a b : G) => a * b))
    (hw : (1 : G) ∈ W) (hc : c 1 = 0)
    (bi : CosetChart.BiChart E W (CosetChart.polydiscs A F t) c j)
    (normal : ∀ a ∈ N, ∀ x ∈ CosetChart.shiftSet W a,
      x ∈ N ↔ (CosetChart.shiftC c a x).1 = 0) :
    SubgroupSlices E A F N := by
  let D := CosetChart.polydiscs A F t
  have op : IsOpen D := by
    cases bi
    first
    | assumption
    | exact isOpen_ball.prod isOpen_ball
    | exact isOpen_ball
    | exact (isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const)
  have inv : ∀ z ∈ D, j z ∈ W ∧ c (j z) = z := by
    cases bi
    first
    | assumption
    | have into : ∀ z ∈ D, j z ∈ W := by assumption
      have right : ∀ z ∈ D, c (j z) = z := by assumption
      exact fun z hz => ⟨into z hz, right z hz⟩
  have base (x : G) (hx : x ∈ W) : x ∈ N ↔ (c x).1 = 0 := by
    have hx' : x ∈ CosetChart.shiftSet W (1 : G) := by
      simpa [CosetChart.shiftSet] using hx
    simpa [CosetChart.shiftC, hc] using normal 1 N.one_mem x hx'
  intro a ha
  let f : G → G := fun x => a⁻¹ * x
  let g : G → G := fun x => a * x
  have hf : ChartDiff E E f := leftTranslation hm a⁻¹
  have hg : ChartDiff E E g := leftTranslation hm a
  have fg (x : G) : f (g x) = x := by
    change a⁻¹ * (a * x) = x
    rw [← mul_assoc, inv_mul_cancel, one_mul]
  have gf (x : G) : g (f x) = x := by
    change a * (a⁻¹ * x) = x
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  have hfa : f a = 1 := inv_mul_cancel a
  refine ⟨f ⁻¹' W, D, c ∘ f, g ∘ j, bi.openW.preimage hf.1, op, ?_, ?_, ?_, ?_⟩
  · change f a ∈ W
    rw [hfa]
    exact hw
  · change c (f a) = 0
    rw [hfa]
    exact hc
  · intro x hx
    change f x ∈ W at hx
    have dx : DifferentiableAt ℂ ((c ∘ f) ∘ uncoord E x) 0 :=
      chartPrecompose hf (bi.forward (f x) hx)
    refine ⟨bi.maps (f x) hx, ?_, chartContinuous dx, dx, ?_⟩
    · change g (j (c (f x))) = x
      rw [bi.left _ hx, gf]
    · have mem : x ∈ N ↔ f x ∈ N := by
        constructor
        · intro h
          exact N.mul_mem (N.inv_mem ha) h
        · intro h
          have h' : g (f x) ∈ N := N.mul_mem ha h
          rw [gf] at h'
          exact h'
      exact mem.trans (base _ hx)
  · intro z hz
    have hj : ContinuousAt j z := (bi.back z hz).1
    have dj : DifferentiableAt ℂ (coord E (j z) ∘ j) z := (bi.back z hz).2
    refine ⟨?_, ?_, hg.1.continuousAt.comp hj, chartPostcompose hg hj dj⟩
    · change f (g (j z)) ∈ W
      rw [fg]
      exact (inv z hz).1
    · change c (f (g (j z))) = z
      rw [fg]
      exact (inv z hz).2

end SubgroupCoordinates

section PrincipalPresentation

/-- Ordinary equivariant product trivializations give the principal atlas
used below. The transition from j to i is obtained by reading the j-section
in the i-frame. Values of these functions away from their chart domains
are immaterial. All regularity requirements are local to the indicated
open sets. -/
theorem principalFromTrivializations
    {B E S G P ι : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace S] [ChartedSpace B S]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace P]
    {U : Domains S ι}
    (π : P → S) (σ : ι → S → G → P) (κ : ι → P → G) (r : P → G → P)
    (hπ : Continuous π)
    (hp : ∀ i s, s ∈ U.dom i → ∀ a, π (σ i s a) = s)
    (hf : ∀ i s, s ∈ U.dom i → ∀ a, κ i (σ i s a) = a)
    (hk : ∀ i p, π p ∈ U.dom i → σ i (π p) (κ i p) = p)
    (ck : ∀ i p, π p ∈ U.dom i → ContinuousAt (κ i) p)
    (cs : ∀ i s, s ∈ U.dom i → ∀ a,
      ContinuousAt (fun z : S × G => σ i z.1 z.2) (s,a))
    (r1 : ∀ p, r p 1 = p)
    (rm : ∀ p g h, r (r p g) h = r p (g * h))
    (ro : ∀ p g, π (r p g) = π p)
    (re : ∀ i s, s ∈ U.dom i → ∀ g h, r (σ i s g) h = σ i s (g * h))
    (hol : ∀ i j s, s ∈ U.dom i → s ∈ U.dom j →
      let τ : S → G := fun t => κ i (σ j t 1)
      ContinuousAt τ s ∧ DifferentiableAt ℂ
        (fun b : B => coord E (τ s) (τ (uncoord B s b))) 0) :
    ∃ D : Principal U G P, D.proj = π ∧ D.frame = σ ∧ D.fiber = κ ∧
      D.right = r ∧ (∀ i j s, D.transition i j s = κ i (σ j s 1)) ∧
      Principal.Holomorphic B E D := by
  let C : ProductAtlas U G P := by
    first
    | exact ⟨π, σ, κ, hπ, hp, hf, hk, ck, cs⟩
    | exact ⟨π, κ, σ, hπ, hp, hf, hk, ck, cs⟩
  have sr (i j : ι) (s : S) (hi : s ∈ U.dom i) (hj : s ∈ U.dom j) :
      σ j s 1 = r (σ i s 1) (κ i (σ j s 1)) := by
    rw [re i s hi, one_mul]
    have hm : π (σ j s 1) ∈ U.dom i := by
      rw [hp j s hj]
      exact hi
    have h := hk i (σ j s 1) hm
    rw [hp j s hj] at h
    exact h.symm
  let D : Principal U G P := {
    toProductAtlas := C
    right := r
    right_one := r1
    right_mul := rm
    over_right := ro
    equivariant := re
    transition := fun i j s => κ i (σ j s 1)
    section_rule := sr }
  exact ⟨D, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, hol⟩

/-- The imported holomorphic principal atlas condition is precisely
continuity and complex differentiability of the transition functions at
points of the overlaps. -/
theorem principalCriterion
    {B E S G P ι : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace S] [ChartedSpace B S]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace P]
    {U : Domains S ι} (D : Principal U G P) :
    Principal.Holomorphic B E D ↔
      ∀ i j s, s ∈ U.dom i → s ∈ U.dom j →
        ContinuousAt (D.transition i j) s ∧ DifferentiableAt ℂ
          (fun b : B => coord E (D.transition i j s)
            (D.transition i j (uncoord B s b))) 0 := Iff.rfl

end PrincipalPresentation

section BundleCoordinates

variable {S ι G P Q Y : Type*}
  [TopologicalSpace S] [Group G] [TopologicalSpace G] [TopologicalSpace P]
  [Group Q] [TopologicalSpace Q] [TopologicalSpace Y]
  [MulAction G Y] [MulAction Q Y]
  {U : Domains S ι}

private theorem openCover (U : Domains S ι) :
    (∀ i, IsOpen (U.dom i)) ∧ (∀ s, ∃ i, s ∈ U.dom i) := by
  rcases U with ⟨u, ho, hc⟩
  constructor <;> assumption

/-- The quotient topology of the diagonal action, tested on saturated
subsets of P × Y, is the topology read in the associated product charts.
The convention identifies (p g,y) with (p,g y). -/
theorem associatedOpen (D : Principal U G P)
    (ha : Continuous (fun z : G × Y => z.1 • z.2))
    (T : Set (P × Y))
    (sat : ∀ (p : P) (g : G) (y : Y),
      (D.right p g,y) ∈ T ↔ (p,g • y) ∈ T) :
    IsOpen T ↔ ∀ i : ι, IsOpen {z : S × Y |
      z.1 ∈ U.dom i ∧ (D.frame i z.1 1,z.2) ∈ T} := by
  obtain ⟨ho, hc⟩ := openCover U
  have cp : Continuous D.proj := by
    have aux (A : ProductAtlas U G P) : Continuous A.proj := by
      cases A
      assumption
    exact aux D.toProductAtlas
  constructor
  · intro ht i
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have h1 : {w : S × Y | w.1 ∈ U.dom i} ∈ 𝓝 z :=
      ((ho i).preimage continuous_fst).mem_nhds hz.1
    let onePair : S × Y → S × G := fun w => (w.1,1)
    have ca : ContinuousAt onePair z :=
      (continuous_fst.prodMk continuous_const).continuousAt
    have cf0 : ContinuousAt (fun v : S × G => D.frame i v.1 v.2) (onePair z) :=
      D.cont_frame i z.1 hz.1 1
    have cf : ContinuousAt (fun w : S × Y => D.frame i w.1 1) z :=
      cf0.comp ca
    have cf' : ContinuousAt (fun w : S × Y => (D.frame i w.1 1,w.2)) z :=
      cf.prodMk continuousAt_snd
    have h2 : {w : S × Y | (D.frame i w.1 1,w.2) ∈ T} ∈ 𝓝 z :=
      cf' (ht.mem_nhds hz.2)
    exact inter_mem h1 h2
  · intro ht
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨i,hi⟩ := hc (D.proj z.1)
    have rel (p : P) (y : Y) (hp : D.proj p ∈ U.dom i) :
        (D.frame i (D.proj p) 1,D.fiber i p • y) ∈ T ↔ (p,y) ∈ T := by
      have h := sat (D.frame i (D.proj p) 1) (D.fiber i p) y
      rw [D.equivariant i _ hp, one_mul, D.frame_fiber i p hp] at h
      exact h.symm
    let c : P × Y → S × Y := fun w => (D.proj w.1,D.fiber i w.1 • w.2)
    have cf : ContinuousAt (fun w : P × Y => D.fiber i w.1) z :=
      (D.cont_fiber i z.1 hi).comp continuousAt_fst
    have cg : ContinuousAt (fun w : P × Y => (D.fiber i w.1,w.2)) z :=
      cf.prodMk continuousAt_snd
    have cc : ContinuousAt c z :=
      (cp.comp continuous_fst).continuousAt.prodMk (ha.continuousAt.comp cg)
    have hz' : c z ∈ {w : S × Y | w.1 ∈ U.dom i ∧ (D.frame i w.1 1,w.2) ∈ T} :=
      ⟨hi, (rel z.1 z.2 hi).mpr hz⟩
    have hn : {w : P × Y | D.proj w.1 ∈ U.dom i ∧
        (D.frame i (D.proj w.1) 1,D.fiber i w.1 • w.2) ∈ T} ∈ 𝓝 z :=
      cc ((ht i).mem_nhds hz')
    apply Filter.mem_of_superset hn
    intro w hw
    exact (rel w.1 w.2 hw.1).mp hw.2

/-- Coordinate equations for effective reduction. Surjectivity of q makes
the representatives on the right range over every effective orbit. -/
def BundleEquations (D : Principal U G P) (q : G →* Q) (Y : Type*)
    [TopologicalSpace Y] [MulAction G Y] [MulAction Q Y] : Prop :=
  (∀ i, IsOpen (U.dom i)) ∧ (∀ s, ∃ i, s ∈ U.dom i) ∧
  Function.Surjective (coset D q) ∧
  (∀ W, IsOpen W ↔ IsOpen (coset D q ⁻¹' W)) ∧
  (∀ i j s, s ∈ U.dom i → s ∈ U.dom j → ∀ g : G,
    q (D.fiber i (D.frame j s g)) = q (D.transition i j s) * q g) ∧
  (∀ (p u : P) (y z : Y),
    (∃ g : G, D.right p g = u ∧ g • z = y) ↔
    ∃ g : G, coset D q (D.right p g) = coset D q u ∧ q g • z = y) ∧
  (∀ (i : ι) (p u : P), D.proj p ∈ U.dom i → D.proj u ∈ U.dom i →
    (coset D q p = coset D q u ↔
      D.proj p = D.proj u ∧ q (D.fiber i p) = q (D.fiber i u)) ∧
    ∀ y z : Y, (∃ g : G, D.right p g = u ∧ g • z = y) ↔
      (D.proj p,D.fiber i p • y) = (D.proj u,q (D.fiber i u) • z)) ∧
  ∀ T : Set (P × Y),
    (∀ (p : P) (g : G) (y : Y), (D.right p g,y) ∈ T ↔ (p,g • y) ∈ T) →
    (IsOpen T ↔ ∀ i : ι, IsOpen {z : S × Y |
      z.1 ∈ U.dom i ∧ (D.frame i z.1 1,z.2) ∈ T})

private theorem equations (D : Principal U G P) (q : G →* Q)
    (ha : Continuous (fun z : G × Y => z.1 • z.2))
    (hact : ∀ (g : G) (y : Y), q g • y = g • y) :
    BundleEquations D q Y := by
  obtain ⟨ho,hc⟩ := openCover U
  have move (i : ι) (p : P) (hp : D.proj p ∈ U.dom i) (g : G) :
      D.right p g = D.frame i (D.proj p) (D.fiber i p * g) :=
    (congrArg (fun v : P => D.right v g) (D.frame_fiber i p hp)).symm.trans
      (D.equivariant i (D.proj p) hp (D.fiber i p) g)
  have fiber (i : ι) (p : P) (hp : D.proj p ∈ U.dom i) (g : G) :
      D.fiber i (D.right p g) = D.fiber i p * g := by
    rw [move i p hp, D.fiber_frame i _ hp]
  refine ⟨ho, hc, ?_, fun _ => Iff.rfl, ?_, ?_, ?_, associatedOpen D ha⟩
  · intro x
    refine Quotient.inductionOn x ?_
    intro p
    exact ⟨p,rfl⟩
  · intro i j s hi hj g
    have e := D.equivariant j s hj 1 g
    rw [D.section_rule i j s hi hj, D.right_mul, D.equivariant i s hi] at e
    simp only [one_mul] at e
    rw [← e, D.fiber_frame i s hi, map_mul]
  · intro p u y z
    constructor
    · rintro ⟨g,he,hz⟩
      exact ⟨g, congrArg (coset D q) he, (hact g z).trans hz⟩
    · rintro ⟨g,he,hz⟩
      rw [coset_eq] at he
      obtain ⟨k,hk,he⟩ := he
      refine ⟨g * k, (D.right_mul p g k).symm.trans he, ?_⟩
      rw [← hact (g * k) z, map_mul, hk, mul_one]
      exact hz
  · intro i p u hp hu
    have reach (h : D.proj p = D.proj u) :
        D.right p ((D.fiber i p)⁻¹ * D.fiber i u) = u := by
      rw [move i p hp, ← mul_assoc, mul_inv_cancel, one_mul, h, D.frame_fiber i u hu]
    constructor
    · rw [coset_eq]
      constructor
      · rintro ⟨g,hg,rfl⟩
        rw [D.over_right, fiber i p hp g, map_mul, hg, mul_one]
        exact ⟨rfl,rfl⟩
      · rintro ⟨he,hf⟩
        refine ⟨(D.fiber i p)⁻¹ * D.fiber i u, ?_, reach he⟩
        rw [map_mul, map_inv, hf, inv_mul_cancel]
    · intro y z
      rw [hact (D.fiber i u) z]
      constructor
      · rintro ⟨g,rfl,rfl⟩
        rw [D.over_right, fiber i p hp g, mul_smul]
      · intro h
        have h1 : D.proj p = D.proj u := congrArg Prod.fst h
        have h2 : D.fiber i p • y = D.fiber i u • z := congrArg Prod.snd h
        refine ⟨(D.fiber i p)⁻¹ * D.fiber i u, reach h1, ?_⟩
        rw [mul_smul, ← h2, inv_smul_smul]

end BundleCoordinates

section AssociatedQuotients

variable {S ι G P : Type*} [TopologicalSpace S] [Group G]
  [TopologicalSpace G] [TopologicalSpace P] {U : Domains S ι}

/-- The equations for the actual diagonal setoid and its quotient topology.
The equality of representatives uses the same group element on both factors. -/
def AssociatedOrbits (D : Principal U G P) (Y : Type*)
    [TopologicalSpace Y] [MulAction G Y] : Prop :=
  (∀ u v : P × Y, (ReductionCharts.diagonal D Y).r u v ↔
    ∃ g : G, D.right u.1 g = v.1 ∧ g • v.2 = u.2) ∧
  (∀ (p : P) (y : Y), assocClass D p y =
    Quotient.mk (ReductionCharts.diagonal D Y) (p,y)) ∧
  (∀ (p r : P) (y w : Y), assocClass D p y = assocClass D r w ↔
    ∃ g : G, D.right p g = r ∧ g • w = y) ∧
  (∀ z : Associated D Y, ∃ p y, assocClass D p y = z) ∧
  (∀ O : Set (Quotient (ReductionCharts.diagonal D Y)),
    IsOpen O ↔ IsOpen {z : P × Y | assocClass D z.1 z.2 ∈ O})

theorem associatedOrbits (D : Principal U G P) (Y : Type*)
    [TopologicalSpace Y] [MulAction G Y] : AssociatedOrbits D Y := by
  refine ⟨fun _ _ => Iff.rfl, fun _ _ => rfl, ?_, ?_, fun _ => Iff.rfl⟩
  · intro p r y w
    exact assoc_eq D p r y w
  · intro z
    exact pair_rep D z

end AssociatedQuotients

section HolomorphicProductMaps

/-- Test the actual map in the product charts by inserting the source
frame and applying the target fiber coordinate. Since the map covers the
identity, its base component in centered coordinates is the first projection. -/
def HolomorphicInFrames (B V : Type*)
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {S ι Y X Z : Type*} [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace Y] [ChartedSpace V Y]
    [TopologicalSpace X] [TopologicalSpace Z] {U : Domains S ι}
    (C : ProductAtlas U Y X) (H : ProductAtlas U Y Z) (f : X → Z) : Prop :=
  (∀ x, H.proj (f x) = C.proj x) ∧
  ∀ i j s, s ∈ U.dom i → s ∈ U.dom j → ∀ y : Y,
    let r : S → Y → Y := fun t v => H.fiber i (f (C.frame j t v))
    ContinuousAt (fun p : S × Y => (p.1,r p.1 p.2)) (s,y) ∧
    DifferentiableAt ℂ (fun u : B × V =>
      (u.1, coord V (r s y) (r (uncoord B s u.1) (uncoord V y u.2)))) (0,0)

/-- The imported coordinate formulas hold on an open overlap, so they
can be substituted in both the continuity and derivative tests for the
actual map. This also applies to transition maps of a single atlas. -/
theorem readActualCharts {B V S ι Y X Z : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace Y] [ChartedSpace V Y]
    [TopologicalSpace X] [TopologicalSpace Z] {U : Domains S ι}
    {C : ProductAtlas U Y X} {H : ProductAtlas U Y Z}
    {f : X → Z} {k : ι → ι → S → Y → Y}
    (h : InCharts B V C H f k) : HolomorphicInFrames B V C H f := by
  obtain ⟨ho,_⟩ := openCover U
  refine ⟨h.over, ?_⟩
  intro i j s hi hj y
  let r : S → Y → Y := fun t v => H.fiber i (f (C.frame j t v))
  let I := U.dom i ∩ U.dom j
  have hn : I ∈ 𝓝 s := inter_mem ((ho i).mem_nhds hi) ((ho j).mem_nhds hj)
  have er (t : S) (ht : t ∈ I) (v : Y) : r t v = k i j t v :=
    h.formula i j t ht.1 ht.2 v
  have hd := h.holomorphic i j s hi hj y
  constructor
  · have near : ∀ᶠ p : S × Y in 𝓝 (s,y), p.1 ∈ I :=
      (continuous_fst.tendsto (s,y)) hn
    have eq : (fun p : S × Y => (p.1,k i j p.1 p.2)) =ᶠ[𝓝 (s,y)]
        (fun p : S × Y => (p.1,r p.1 p.2)) := by
      filter_upwards [near] with p hp
      rw [er p.1 hp p.2]
    exact continuityGerm hd.1 eq
  · have near : ∀ᶠ u : B × V in 𝓝 ((0 : B),(0 : V)), uncoord B s u.1 ∈ I :=
      ((uncoord_tendsto B s).comp (continuous_fst.tendsto ((0 : B),(0 : V)))) hn
    have eq : (fun u : B × V => (u.1,jointCoords B V V r s y u)) =ᶠ[𝓝 ((0 : B),(0 : V))]
        (fun u : B × V => (u.1,jointCoords B V V (k i j) s y u)) := by
      filter_upwards [near] with u hu
      unfold jointCoords
      rw [er s ⟨hi,hj⟩ y, er (uncoord B s u.1) hu (uncoord V y u.2)]
    exact (hd.2.hasFDerivAt.congr_of_eventuallyEq eq).differentiableAt

end HolomorphicProductMaps

section ComparisonDetails

variable {B A V S ι G P Q Y : Type*}
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace S] [ChartedSpace B S]
  [Group G] [TopologicalSpace G] [TopologicalSpace P]
  [Group Q] [TopologicalSpace Q] [ChartedSpace A Q]
  [TopologicalSpace Y] [ChartedSpace V Y] [MulAction G Y] [MulAction Q Y]
  {U : Domains S ι} {D : Principal U G P} {q : G →* Q}

/-- Concrete conclusions about the quotient principal bundle and the two
associated orbit spaces. The final uniqueness assertion characterizes the
canonical isomorphism by its action on representatives. -/
def Realization (J : Comparison B A V D q Y) : Prop :=
  AssociatedOrbits D Y ∧ AssociatedOrbits J.bundle Y ∧
  (∀ p, J.bundle.proj (coset D q p) = D.proj p) ∧
  (∀ p g, J.bundle.right (coset D q p) (q g) = coset D q (D.right p g)) ∧
  (∀ i p, D.proj p ∈ U.dom i →
    J.bundle.fiber i (coset D q p) = q (D.fiber i p)) ∧
  (∀ i j s, J.bundle.transition i j s = q (D.transition i j s)) ∧
  (∀ i j s, s ∈ U.dom i → s ∈ U.dom j →
    ContinuousAt (J.bundle.transition i j) s ∧ DifferentiableAt ℂ
      (fun b : B => coord A (J.bundle.transition i j s)
        (J.bundle.transition i j (uncoord B s b))) 0) ∧
  (∀ i : ι, ∃ e : ({s : S // s ∈ U.dom i} × Q) ≃ₜ
        {z : Reduced D q // J.bundle.proj z ∈ U.dom i},
    ∀ (s : {s : S // s ∈ U.dom i}) (a : Q),
      (e (s,a)).1 = J.bundle.frame i s.1 a) ∧
  Function.Surjective J.bundle.proj ∧
  (∀ p r, J.bundle.proj r = J.bundle.proj p → ∃! a : Q, J.bundle.right p a = r) ∧
  Continuous (fun z : Reduced D q × Q => J.bundle.right z.1 z.2) ∧
  HolomorphicInFrames B A J.bundle.toProductAtlas J.bundle.toProductAtlas id ∧
  (∀ p y, J.original.proj (assocClass D p y) = D.proj p) ∧
  (∀ p y, J.effective.proj (assocClass J.bundle p y) = J.bundle.proj p) ∧
  (∀ i p, D.proj p ∈ U.dom i → ∀ y : Y,
    J.original.fiber i (assocClass D p y) = D.fiber i p • y ∧
    J.effective.fiber i (assocClass J.bundle (coset D q p) y) = q (D.fiber i p) • y) ∧
  HolomorphicInFrames B V J.original J.original id ∧
  HolomorphicInFrames B V J.effective J.effective id ∧
  (∀ (p : P) (y : Y), J.iso (Quotient.mk (ReductionCharts.diagonal D Y) (p,y)) =
    Quotient.mk (ReductionCharts.diagonal J.bundle Y) (coset D q p,y)) ∧
  (∀ (p : P) (y : Y), J.iso.symm (assocClass J.bundle (coset D q p) y) =
    assocClass D p y) ∧
  (∀ i s, s ∈ U.dom i → ∀ y,
    J.effective.fiber i (J.iso (J.original.frame i s y)) = y ∧
    J.original.fiber i (J.iso.symm (J.effective.frame i s y)) = y) ∧
  (∀ i j s, s ∈ U.dom i → s ∈ U.dom j → ∀ y : Y,
    J.effective.fiber i (J.iso (J.original.frame j s y)) = D.transition i j s • y ∧
    J.original.fiber i (J.iso.symm (J.effective.frame j s y)) = D.transition i j s • y) ∧
  HolomorphicInFrames B V J.original J.effective J.iso ∧
  HolomorphicInFrames B V J.effective J.original J.iso.symm ∧
  ∀ f : Associated D Y → Associated J.bundle Y,
    (∀ p y, f (assocClass D p y) = assocClass J.bundle (coset D q p) y) → f = ⇑J.iso

/-- Apply the proved principal and associated chart constructions, then
check holomorphy of the resulting maps themselves in every pair of frames. -/
theorem realization (J : Comparison B A V D q Y) : Realization J := by
  refine ⟨associatedOrbits D Y, associatedOrbits J.bundle Y,
    J.base_class, J.act_class, J.fiber_class, J.transition_class,
    J.hol_principal, J.product_charts, J.surjective, J.torsor,
    J.continuous_action, readActualCharts J.principal_changes,
    J.original_proj, J.effective_proj, ?_, readActualCharts J.original_changes,
    readActualCharts J.effective_changes, J.canonical, ?_, J.local_identity, ?_,
    readActualCharts J.forward, readActualCharts J.backward, ?_⟩
  · intro i p hp y
    exact ⟨J.original_coord i p hp y, J.effective_coord i p hp y⟩
  · intro p y
    rw [← J.canonical p y]
    exact J.iso.symm_apply_apply _
  · intro i j s hi hj y
    exact ⟨J.forward.formula i j s hi hj y, J.backward.formula i j s hi hj y⟩
  · intro f hf
    funext x
    obtain ⟨p,y,rfl⟩ := pair_rep D x
    exact (hf p y).trans (J.canonical p y).symm

end ComparisonDetails

end EffectiveReduction

open EffectiveReduction

/-- Effective reduction in Corollary 3.2.

The hypotheses spell out joint complex differentiability in open centered
charts for multiplication and the action, and complex differentiability
of inversion. The real exponential derivatives give the infinitesimal
fields R and T. The ambient zero-slice charts exhibit the embedded complex
subgroup. Its tangent vectors are specified by actual complex curve germs.
The quotient differential is surjective with kernel R.ker, and T is
injective. The same quotient and descended action work for every principal
atlas whose transition functions are holomorphic on overlaps. The resulting
homeomorphism on associated orbit spaces is holomorphic in both directions
and sends [p,y] to [pN,y]. -/
theorem effectiveQuotientInfinitesimalAction
    {E V G Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ, E) 1 G]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℂ, V) 1 Y]
    [MulAction G Y]
    (hmul : Continuous (fun p : G × G => p.1 * p.2) ∧
      ∀ g h : G, ∃ W : Set (E × E), IsOpen W ∧ (0,0) ∈ W ∧
        DifferentiableOn ℂ (fun u : E × E =>
          coord E (g * h) (uncoord E g u.1 * uncoord E h u.2)) W)
    (hinv : Continuous (fun g : G => g⁻¹) ∧
      ∀ g : G, DifferentiableAt ℂ
        (fun u : E => coord E (g⁻¹) ((uncoord E g u)⁻¹)) 0)
    (haction : Continuous (fun p : G × Y => p.1 • p.2) ∧
      ∀ (g : G) (y : Y), ∃ W : Set (E × V), IsOpen W ∧ (0,0) ∈ W ∧
        DifferentiableOn ℂ (fun u : E × V =>
          coord V (g • y) (uncoord E g u.1 • uncoord V y u.2)) W) :
    let mulHol : HolomorphicPair E E E (fun (g h : G) => g * h) := hmul
    let d := Module.finrank ℂ E
    let K := commonKernel E V G Y 1
    let r := d - Module.finrank ℂ K
    let A := Fin r → ℂ
    let F := Fin (d - r) → ℂ
    let N := CosetChart.ineffective G Y
    (∀ g : G, g ∈ N ↔ ∀ y : Y, g • y = y) ∧
    (∀ ξ : E, expCurve mulHol ξ 0 = 1 ∧
      ∀ y : Y, HasRealDerivAt
        (fun t : ℝ => coord V y (expCurve mulHol ξ t • y))
        (rho E V G Y ξ y) 0 ∧
        rho E V G Y ξ y = orbitD E V (1 : G) y ξ) ∧
    ∃ R : E →ₗ[ℂ] ↥(holomorphicFields V Y),
      (∀ ξ, (R ξ).val = rho E V G Y ξ) ∧
      (∀ ξ : E, ∀ y : Y, HasDerivAt
        (fun t : ℂ => coord V y (uncoord E (1 : G) (t • ξ) • y))
        ((R ξ).val y) 0) ∧
      R.ker = (rho E V G Y).ker ∧ R.ker = K ∧
      (R.ker : Set E) = CosetChart.tangentVectors E N ∧
      (∀ v : E, v ∈ R.ker ↔
        ∃ (γ : ℂ → G) (l : ℂ →L[ℂ] E),
          γ 0 = 1 ∧ ContinuousAt γ 0 ∧ (∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ N) ∧
          HasFDerivAt (coord E (1 : G) ∘ γ) l 0 ∧ l 1 = v) ∧
      SubgroupSlices E A F N ∧
      (∃ t : ℝ, 0 < t ∧ ∃ (W : Set G) (c : G → A × F) (j : A × F → G),
        (1 : G) ∈ W ∧ c 1 = 0 ∧
        CosetChart.BiChart E W (CosetChart.polydiscs A F t) c j ∧
        (∀ g ∈ W, ∀ h ∈ W,
          CosetChart.leftCoset N g = CosetChart.leftCoset N h ↔
            (c g).1 = (c h).1) ∧
        (CosetChart.du E c 1).ker = R.ker ∧
        CosetChart.EmbeddedLieCharts E N W t c j ∧
        (∀ a ∈ N, ∀ x ∈ CosetChart.shiftSet W a,
          x ∈ N ↔ (CosetChart.shiftC c a x).1 = 0)) ∧
      ∃ hn : N.Normal,
        letI : N.Normal := hn
        let Q := G ⧸ N
        let q : G →* Q := QuotientGroup.mk' N
        IsClosed (N : Set G) ∧ Continuous q ∧ IsOpenMap q ∧
        Function.Surjective q ∧ IsTopologicalGroup Q ∧ T2Space Q ∧
        (SecondCountableTopology G → SecondCountableTopology Q) ∧
        (∀ g : G, q g = 1 ↔ g ∈ N) ∧
        ∃ (C : ChartedSpace A Q) (act : MulAction Q Y),
          letI := C
          letI := act
          ∃ hM : IsManifold 𝓘(ℂ, A) 1 Q,
            letI := hM
            ∃ hQ : (HolomorphicPair A A A (fun (a b : Q) => a * b) ∧
              ChartDiff A A (fun a : Q => a⁻¹)),
            ChartDiff E A (⇑q) ∧
            QuotientCharts.LocalSections E A q ∧
            (∀ g : G, DifferentiableAt ℂ
                (fun u : E => coord A (q g) (q (uncoord E g u))) 0 ∧
              Function.Surjective (fderiv ℂ
                (fun u : E => coord A (q g) (q (uncoord E g u))) 0)) ∧
            (∀ (g : G) (y : Y), q g • y = g • y) ∧
            HolomorphicPair A V V (fun (a : Q) (y : Y) => a • y) ∧
            ((chartD E A (⇑q) (1 : G)).ker : Set E) =
              CosetChart.tangentVectors E N ∧
            (chartD E A (⇑q) (1 : G)).ker = R.ker ∧
            (rho A V Q Y).comp (chartD E A (⇑q) (1 : G)) = rho E V G Y ∧
            Function.Injective (rho A V Q Y) ∧
            ∃ T : A →ₗ[ℂ] ↥(holomorphicFields V Y),
              (∀ ξ, (T ξ).val = rho A V Q Y ξ) ∧
              (∀ ξ : A, ∀ y : Y, HasDerivAt
                (fun t : ℂ => coord V y (uncoord A (1 : Q) (t • ξ) • y))
                ((T ξ).val y) 0) ∧
              (∀ ξ : A, expCurve hQ.1 ξ 0 = 1 ∧
                ∀ y : Y, HasRealDerivAt
                  (fun t : ℝ => coord V y (expCurve hQ.1 ξ t • y))
                  ((T ξ).val y) 0) ∧
              T.comp (chartD E A (⇑q) (1 : G)) = R ∧
              Function.Injective T ∧
              ∀ {B S P ι : Type*}
                [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
                [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
                [TopologicalSpace P] {U : Domains S ι} (D : Principal U G P),
                (∀ i j s, s ∈ U.dom i → s ∈ U.dom j →
                  ContinuousAt (D.transition i j) s ∧ DifferentiableAt ℂ
                    (fun b : B => coord E (D.transition i j s)
                      (D.transition i j (uncoord B s b))) 0) →
                (∀ p u : P, coset D q p = coset D q u ↔
                  ∃ g : G, g ∈ N ∧ D.right p g = u) ∧
                BundleEquations D q Y ∧
                ∃ J : Comparison B A V D q Y, Realization J := by
  have hG : HolomorphicPair E E E (fun (g h : G) => g * h) ∧
      ChartDiff E E (fun g : G => g⁻¹) := ⟨hmul,hinv⟩
  have ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y) := haction
  let N := CosetChart.ineffective G Y
  let A := Fin (Module.finrank ℂ E -
    Module.finrank ℂ ↥(commonKernel E V G Y 1)) → ℂ
  obtain ⟨hexp,hK,_⟩ :=
    finiteOrbitDifferentialTest (E := E) (V := V) (G := G) (Y := Y) hG ha
  obtain ⟨R,hR,hRker,hRder⟩ :=
    liftAction (E := E) (V := V) (G := G) (Y := Y) hG ha
  obtain ⟨_,hclosed,hLie,hslices⟩ :=
    actionKernelCosetCoordinates (E := E) (V := V) (G := G) (Y := Y) hG ha
  have hRK : R.ker = commonKernel E V G Y 1 := hRker.trans hK.symm
  have hTangent : (R.ker : Set E) = CosetChart.tangentVectors E N := by
    rw [hRK]
    exact hLie.symm
  refine ⟨fun _ => Iff.rfl, hexp, R, hR, hRder, hRker, hRK, hTangent,
    Set.ext_iff.mp hTangent, ?_, ?_, ?_⟩
  · obtain ⟨t,ht,W,c,j,hw,hc,hbi,hcos,hdu,hemb⟩ := hslices
    exact translatedSlices hG.1 hw hc hbi hemb.normalForm
  · obtain ⟨t,ht,W,c,j,hw,hc,hbi,hcos,hdu,hemb⟩ := hslices
    exact ⟨t,ht,W,c,j,hw,hc,hbi,hcos,hdu.trans hRK.symm,hemb,hemb.normalForm⟩
  · obtain ⟨hn,_,hc,ho,hs,ht,hT,hcount,C,act,hM,hm,hd,
        hsections,hsurj,hact,ha',hqker,hfactor,hzero⟩ :=
      holomorphicActionQuotientAtlas (E := E) (V := V) (G := G) (Y := Y) hG ha
    letI : N.Normal := hn
    let Q := G ⧸ N
    let q : G →* Q := QuotientGroup.mk' N
    letI := C
    letI := act
    letI := hM
    have hmem (g : G) : q g = 1 ↔ g ∈ N := by
      change (QuotientGroup.mk g : G ⧸ N) = 1 ↔ g ∈ N
      simp only [QuotientGroup.eq_one_iff]
    have hker : (chartD E A (⇑q) (1 : G)).ker = R.ker := by
      apply SetLike.coe_injective
      exact hqker.trans hTangent.symm
    obtain ⟨T,hval,hkerT,hderT⟩ :=
      liftAction (E := A) (V := V) (G := Q) (Y := Y) hm ha'
    have hexpQ :=
      (finiteOrbitDifferentialTest (E := A) (V := V) (G := Q) (Y := Y) hm ha').1
    have hf : T.comp (chartD E A (⇑q) (1 : G)) = R := by
      apply LinearMap.ext
      intro ξ
      apply Subtype.ext
      change (T (chartD E A (⇑q) (1 : G) ξ)).val = (R ξ).val
      rw [hval, hR]
      exact congrArg (fun f : E →ₗ[ℂ] (Y → V) => f ξ) hfactor
    have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp (hkerT.trans hzero)
    refine ⟨hn,hclosed,hc,ho,hs,ht,hT,hcount,hmem,C,act,hM,hm,hd,hsections,
      fun g => ⟨hd.2 g, hsurj g⟩,hact,ha',hqker,hker,hfactor,
      LinearMap.ker_eq_bot.mp hzero,T,hval,hderT,?_,hf,hinj,?_⟩
    · intro ξ
      refine ⟨(hexpQ ξ).1, ?_⟩
      intro y
      rw [hval]
      exact ((hexpQ ξ).2 y).1
    · intro B S P ι nB sB fB tS cS mS tP U D hD
      refine ⟨?_, EffectiveReduction.equations D q ha.1 hact, ?_⟩
      · intro p u
        rw [coset_eq]
        change (∃ g : G, q g = 1 ∧ D.right p g = u) ↔
          (∃ g : G, g ∈ N ∧ D.right p g = u)
        exact exists_congr fun g => and_congr (hmem g) Iff.rfl
      · have hol : Principal.Holomorphic B E D :=
          (principalCriterion (B := B) (E := E) D).mpr hD
        -- Use the very same quotient atlas and descended action as above.
        -- The construction descends principal trivializations by q and
        -- gives mutually inverse maps of the associated orbit spaces.
        obtain ⟨J⟩ := compareQuotient D q hol ha hd ho hs hm.1 hact ha'
        exact ⟨J, realization J⟩

end NzLean.HolomorphicConnections

end
