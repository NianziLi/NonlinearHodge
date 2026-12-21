import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
Nonlinear Riemann-Hilbert correspondence, proof of Lemma 3.15,
near line 1315. This is the auxiliary real coordinate Picard operator
used in the smooth-dependence step for horizontal transport.

The open-domain convention is ContDiffOn, so F denotes an arbitrary
ambient extension of the function on Ω. Continuous maps on Time carry
the supremum norm. The four coordinates are ordered as (s,t,y,u).
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NzLean.HolomorphicConnections

universe u

namespace SegmentPicard

abbrev Time : Type := ↥(Set.Icc (0 : ℝ) 1)

-- Bundle a norm-bounded linear function before applying smoothness of
-- continuous linear maps. This applies also to operator-valued functions.
private theorem smooth_linear_of_bound {V W : Type u}
    [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace ℝ V] [NormedSpace ℝ W]
    (n : ℕ) (f : V → W)
    (ha : ∀ x y : V, f (x + y) = f x + f y)
    (hs : ∀ (a : ℝ) (x : V), f (a • x) = a • f x)
    (hb : ∀ x : V, ‖f x‖ ≤ ‖x‖) :
    ContDiffOn ℝ n f Set.univ := by
  let L : V →ₗ[ℝ] W :=
    { toFun := f
      map_add' := fun x y => ha x y
      map_smul' := fun a x => hs a x }
  have hL : ∀ x : V, ‖L x‖ ≤ (1 : ℝ) * ‖x‖ := by
    intro x
    rw [one_mul]
    change ‖f x‖ ≤ ‖x‖
    exact hb x
  let T : V →L[ℝ] W := L.mkContinuous 1 hL
  have hT : ContDiff ℝ n T := T.contDiff
  change ContDiffOn ℝ n T Set.univ
  exact hT.contDiffOn

section Substitution

variable {X Y : Type u} [NormedAddCommGroup X] [NormedAddCommGroup Y]

def pathsIn (U : Set X) : Set C(Time, X) :=
  {v | ∀ r : Time, v r ∈ U}

-- A finite cover of the compact image supplies a single radius both for
-- staying inside the domain and for controlling the oscillation of g.
private theorem uniformAlong {U : Set X} {g : X → Y} {v : C(Time, X)}
    (hU : IsOpen U) (hg : ContinuousOn g U) (hv : v ∈ pathsIn U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : Time, ∀ z : X, dist z (v r) < δ →
      z ∈ U ∧ dist (g z) (g (v r)) < ε := by
  classical
  have localControl (r : Time) :
      ∃ d : ℝ, 0 < d ∧ Metric.ball (v r) d ⊆
        U ∩ g ⁻¹' Metric.ball (g (v r)) (ε / 2) := by
    have hu : U ∈ 𝓝 (v r) := hU.mem_nhds (hv r)
    have hc : ContinuousAt g (v r) := hg.continuousAt hu
    have hb : g ⁻¹' Metric.ball (g (v r)) (ε / 2) ∈ 𝓝 (v r) :=
      hc (Metric.ball_mem_nhds _ (half_pos hε))
    exact Metric.mem_nhds_iff.mp (inter_mem hu hb)
  choose d hd hb using localControl
  let balls : Time → Set X := fun r => Metric.ball (v r) (d r / 2)
  have cover : Set.range v ⊆ ⋃ r, balls r := by
    rintro _ ⟨r, rfl⟩
    exact Set.mem_iUnion.mpr ⟨r, Metric.mem_ball_self (half_pos (hd r))⟩
  obtain ⟨T, hT⟩ := (isCompact_range v.continuous).elim_finite_subcover
    balls (fun _ => Metric.isOpen_ball) cover
  have pick (r : Time) : ∃ j ∈ T, dist (v r) (v j) < d j / 2 := by
    have hm : v r ∈ ⋃ j ∈ T, balls j := hT ⟨r, rfl⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hm
    obtain ⟨hjt, hnear⟩ := Set.mem_iUnion.mp hj
    exact ⟨j, hjt, Metric.mem_ball.mp hnear⟩
  have ht : T.Nonempty := by
    obtain ⟨j, hj, _⟩ := pick ⟨0, le_rfl, zero_le_one⟩
    exact ⟨j, hj⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image T (fun j => d j / 2) ht
  refine ⟨d i / 2, half_pos (hd i), ?_⟩
  intro r z hz
  obtain ⟨j, hj, hr⟩ := pick r
  have hzj : dist z (v j) < d j := by
    calc
      dist z (v j) ≤ dist z (v r) + dist (v r) (v j) := dist_triangle _ _ _
      _ < d j / 2 + d j / 2 := add_lt_add (lt_of_lt_of_le hz (hi j hj)) hr
      _ = d j := add_halves _
  have hz' := hb j (Metric.mem_ball.mpr hzj)
  have hr' := hb j (Metric.mem_ball.mpr (hr.trans (half_lt_self (hd j))))
  have h₁ : dist (g z) (g (v j)) < ε / 2 := Metric.mem_ball.mp hz'.2
  have h₂ : dist (g (v j)) (g (v r)) < ε / 2 := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hr'.2
  refine ⟨hz'.1, ?_⟩
  calc
    dist (g z) (g (v r)) ≤ dist (g z) (g (v j)) + dist (g (v j)) (g (v r)) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h₁ h₂
    _ = ε := add_halves _

private theorem dist_eval_lt {v w : C(Time, X)} {δ : ℝ}
    (h : w ∈ Metric.ball v δ) (r : Time) : dist (w r) (v r) < δ := by
  have hd := Metric.mem_ball.mp h
  rw [dist_eq_norm] at hd ⊢
  exact lt_of_le_of_lt ((w - v).norm_coe_le_norm r) hd

theorem pathsIn_open {U : Set X} (hU : IsOpen U) : IsOpen (pathsIn U) := by
  apply Metric.isOpen_iff.mpr
  intro v hv
  obtain ⟨δ, hδ, hnear⟩ := uniformAlong (g := fun x : X => x)
    hU continuous_id.continuousOn hv (show (0 : ℝ) < 1 from zero_lt_one)
  refine ⟨δ, hδ, ?_⟩
  intro w hw r
  exact (hnear r (w r) (dist_eval_lt hw r)).1

-- The fallback extends the substitution operator to the ambient space.
-- On admissible paths its values are precisely pointwise composition.
def composePath (g : X → Y) (v : C(Time, X)) : C(Time, Y) := by
  classical
  exact if h : Continuous (fun r : Time => g (v r)) then
    ⟨fun r => g (v r), h⟩ else 0

theorem composePath_apply {U : Set X} {g : X → Y} (hg : ContinuousOn g U)
    {v : C(Time, X)} (hv : v ∈ pathsIn U) (r : Time) :
    composePath g v r = g (v r) := by
  have hc : Continuous (fun r : Time => g (v r)) := by
    apply continuousOn_univ.mp
    exact hg.comp v.continuous.continuousOn (fun t _ => hv t)
  unfold composePath
  split
  · rfl
  · rename_i hn
    exact (hn hc).elim

variable [NormedSpace ℝ X] [NormedSpace ℝ Y]

-- A continuous field of linear maps acts pointwise on continuous paths.
def actPath (A : C(Time, X →L[ℝ] Y)) (w : C(Time, X)) : C(Time, Y) :=
  ⟨fun r => A r (w r), A.continuous.clm_apply w.continuous⟩

private theorem actPath_bound (A : C(Time, X →L[ℝ] Y)) (w : C(Time, X)) :
    ‖actPath A w‖ ≤ ‖A‖ * ‖w‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg w))).2 ?_
  intro r
  exact ((A r).le_opNorm (w r)).trans
    (mul_le_mul (A.norm_coe_le_norm r) (w.norm_coe_le_norm r)
      (norm_nonneg _) (norm_nonneg _))

def fieldOp (A : C(Time, X →L[ℝ] Y)) : C(Time, X) →L[ℝ] C(Time, Y) :=
  LinearMap.mkContinuous
    { toFun := actPath A
      map_add' := fun v w => ContinuousMap.ext fun r => map_add (A r) (v r) (w r)
      map_smul' := fun a v => ContinuousMap.ext fun r => map_smul (A r) a (v r) }
    ‖A‖ (actPath_bound A)

private theorem fieldOp_apply (A : C(Time, X →L[ℝ] Y))
    (w : C(Time, X)) (r : Time) : fieldOp A w r = A r (w r) := rfl

private theorem fieldOp_add (A B : C(Time, X →L[ℝ] Y)) :
    fieldOp (A + B) = fieldOp A + fieldOp B := by
  apply ContinuousLinearMap.ext
  intro w
  apply ContinuousMap.ext
  intro r
  change fieldOp (A + B) w r = fieldOp A w r + fieldOp B w r
  calc
    fieldOp (A + B) w r = (A + B) r (w r) := fieldOp_apply _ _ _
    _ = A r (w r) + B r (w r) := rfl
    _ = fieldOp A w r + fieldOp B w r := by
      rw [fieldOp_apply A, fieldOp_apply B]

private theorem fieldOp_smul (a : ℝ) (A : C(Time, X →L[ℝ] Y)) :
    fieldOp (a • A) = a • fieldOp A := by
  apply ContinuousLinearMap.ext
  intro w
  apply ContinuousMap.ext
  intro r
  change fieldOp (a • A) w r = a • fieldOp A w r
  calc
    fieldOp (a • A) w r = (a • A) r (w r) := fieldOp_apply _ _ _
    _ = a • A r (w r) := rfl
    _ = a • fieldOp A w r := by rw [fieldOp_apply]

private theorem fieldOp_norm_le (A : C(Time, X →L[ℝ] Y)) : ‖fieldOp A‖ ≤ ‖A‖ := by
  refine (fieldOp A).opNorm_le_bound (norm_nonneg A) ?_
  intro w
  exact actPath_bound A w

private theorem fieldOp_contDiffOn (n : ℕ) :
    ContDiffOn ℝ n (fieldOp (X := X) (Y := Y)) Set.univ :=
  smooth_linear_of_bound
    (V := C(Time, X →L[ℝ] Y))
    (W := C(Time, X) →L[ℝ] C(Time, Y))
    n (fieldOp (X := X) (Y := Y))
    (fieldOp_add (X := X) (Y := Y))
    (fieldOp_smul (X := X) (Y := Y))
    (fieldOp_norm_le (X := X) (Y := Y))

-- The mean value inequality on a small convex ball controls the first
-- Taylor remainder by the oscillation of the derivative on that ball.
private theorem localRemainder {U : Set X} {g : X → Y}
    (hU : IsOpen U) (hg : DifferentiableOn ℝ g U)
    {δ ε : ℝ} {x y : X} (hδ : 0 < δ)
    (hnear : ∀ z : X, dist z x < δ →
      z ∈ U ∧ dist (fderiv ℝ g z) (fderiv ℝ g x) < ε)
    (hy : dist y x < δ) :
    ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ ε * ‖y - x‖ := by
  have hdiff : ∀ z ∈ Metric.ball x δ, DifferentiableAt ℝ g z := by
    intro z hz
    have hzu := (hnear z (Metric.mem_ball.mp hz)).1
    exact (hg z hzu).differentiableAt (hU.mem_nhds hzu)
  have hbound : ∀ z ∈ Metric.ball x δ,
      ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ ε := by
    intro z hz
    rw [← dist_eq_norm]
    exact (hnear z (Metric.mem_ball.mp hz)).2.le
  exact (convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le'
    hdiff hbound (Metric.mem_ball_self hδ) (Metric.mem_ball.mpr hy)

private theorem remainder_apply {U : Set X} {g : X → Y}
    (hc : ContinuousOn g U) (hd : ContinuousOn (fderiv ℝ g) U)
    {v w : C(Time, X)} (hv : v ∈ pathsIn U) (hw : w ∈ pathsIn U) (r : Time) :
    (composePath g w - composePath g v -
      fieldOp (composePath (fderiv ℝ g) v) (w - v)) r =
      g (w r) - g (v r) - fderiv ℝ g (v r) (w r - v r) := by
  change composePath g w r - composePath g v r -
    fieldOp (composePath (fderiv ℝ g) v) (w - v) r = _
  rw [fieldOp_apply (X := X) (Y := Y)]
  change composePath g w r - composePath g v r -
    composePath (fderiv ℝ g) v r (w r - v r) = _
  rw [composePath_apply hc hw, composePath_apply hc hv, composePath_apply hd hv]

-- Compactness makes the Taylor estimate uniform in the time variable.
-- Taking the supremum proves Fréchet differentiability of substitution.
theorem hasFDerivAt_composePath {U : Set X} {g : X → Y}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    {v : C(Time, X)} (hv : v ∈ pathsIn U) :
    HasFDerivAt (composePath g) (fieldOp (composePath (fderiv ℝ g) v)) v := by
  have hd := (contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hg
  have hc := hd.2.continuousOn
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := uniformAlong hU hc hv hε
  filter_upwards [Metric.ball_mem_nhds v hδ] with w hw
  have hwU : w ∈ pathsIn U := fun r => (hnear r (w r) (dist_eval_lt hw r)).1
  change ‖composePath g w - composePath g v -
    fieldOp (composePath (fderiv ℝ g) v) (w - v)‖ ≤ ε * ‖w - v‖
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg (w - v)))).2 ?_
  intro r
  rw [remainder_apply hg.continuousOn hc hv hwU r]
  exact (localRemainder hU hd.1 hδ (hnear r) (dist_eval_lt hw r)).trans
    (mul_le_mul_of_nonneg_left ((w - v).norm_coe_le_norm r) hε.le)

private theorem contDiffOn_fderiv_composePath {U : Set X} {g : X → Y}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (n : ℕ)
    (hi : ContDiffOn ℝ n (composePath (fderiv ℝ g)) (pathsIn U)) :
    ContDiffOn ℝ n (fderiv ℝ (composePath g)) (pathsIn U) := by
  have hl := fieldOp_contDiffOn (X := X) (Y := Y) n
  have hcomp : ContDiffOn ℝ n
      (fun v : C(Time, X) => fieldOp (composePath (fderiv ℝ g) v)) (pathsIn U) :=
    hl.comp hi (fun _ _ => Set.mem_univ _)
  apply hcomp.congr
  intro v hv
  exact (hasFDerivAt_composePath hU hg hv).fderiv

-- Induction over all target spaces allows the next target to be the
-- space of continuous linear maps. Each derivative is obtained by
-- pointwise differentiation followed by the bounded linear field action.
private theorem composePath_nat {U : Set X} (hU : IsOpen U) (n : ℕ) :
    ∀ (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (g : X → Z),
      ContDiffOn ℝ ∞ g U → ContDiffOn ℝ n (composePath g) (pathsIn U) := by
  induction n with
  | zero =>
    intro Z iZ sZ g hg
    rw [Nat.cast_zero, contDiffOn_zero]
    intro v hv
    exact (hasFDerivAt_composePath hU hg hv).continuousAt.continuousWithinAt
  | succ n ih =>
    intro Z iZ sZ g hg
    simp only [Nat.cast_add, Nat.cast_one]
    rw [contDiffOn_succ_iff_fderiv_of_isOpen (pathsIn_open hU)]
    refine ⟨?_, by simp, ?_⟩
    · intro v hv
      exact (hasFDerivAt_composePath hU hg hv).differentiableAt.differentiableWithinAt
    · have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hg).2
      exact contDiffOn_fderiv_composePath hU hg n
        (ih (X →L[ℝ] Z) (fderiv ℝ g) hd)

theorem composePath_contDiffOn {U : Set X} {g : X → Y}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (composePath g) (pathsIn U) := by
  rw [contDiffOn_infty]
  intro n
  exact composePath_nat hU n Y g hg

end Substitution

-- The retraction supplies an ambient real-variable integrand. Its value
-- is the original time everywhere on the interval of integration.
def clipTime (x : ℝ) : Time :=
  ⟨max 0 (min x 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem clipTime_continuous : Continuous clipTime := by
  have h : Continuous (fun x : ℝ => max 0 (min x 1)) :=
    continuous_const.max (continuous_id.min continuous_const)
  exact h.subtype_mk (fun x => (clipTime x).property)

theorem clipTime_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (clipTime x : ℝ) = x := by
  change max 0 (min x 1) = x
  rw [min_eq_left hx.2, max_eq_right hx.1]

abbrev Args (Z : Type u) [TopologicalSpace Z] := ℝ × ℝ × Z × C(Time, Z)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def picardDomain (Ω : Set (ℝ × E)) : Set (Args E) :=
  {p | ∀ r : Time, (p.1 + (r : ℝ) * (p.2.1 - p.1), p.2.2.2 r) ∈ Ω}

-- The joint time and state path is linear in the four parameters.
def curveLinear : Args E →ₗ[ℝ] C(Time, ℝ × E) where
  toFun p := ⟨fun r => (p.1 + (r : ℝ) * (p.2.1 - p.1), p.2.2.2 r), by
    have ht : Continuous (fun r : Time => p.1 + (r : ℝ) * (p.2.1 - p.1)) :=
      continuous_const.add (continuous_subtype_val.mul continuous_const)
    exact ht.prodMk p.2.2.2.continuous⟩
  map_add' p q := by
    apply ContinuousMap.ext
    intro r
    apply Prod.ext
    · change p.1 + q.1 + (r : ℝ) * (p.2.1 + q.2.1 - (p.1 + q.1)) =
        (p.1 + (r : ℝ) * (p.2.1 - p.1)) + (q.1 + (r : ℝ) * (q.2.1 - q.1))
      ring
    · rfl
  map_smul' a p := by
    apply ContinuousMap.ext
    intro r
    apply Prod.ext
    · change a * p.1 + (r : ℝ) * (a * p.2.1 - a * p.1) =
        a * (p.1 + (r : ℝ) * (p.2.1 - p.1))
      ring
    · rfl

def curveMap : Args E →L[ℝ] C(Time, ℝ × E) :=
  (curveLinear (E := E)).mkContinuous 3 (by
    intro p
    have hs : ‖p.1‖ ≤ ‖p‖ := le_max_left ‖p.1‖ ‖p.2‖
    have htail : ‖p.2‖ ≤ ‖p‖ := le_max_right ‖p.1‖ ‖p.2‖
    have ht : ‖p.2.1‖ ≤ ‖p‖ :=
      (le_max_left ‖p.2.1‖ ‖p.2.2‖).trans htail
    have hyu : ‖p.2.2‖ ≤ ‖p‖ :=
      (le_max_right ‖p.2.1‖ ‖p.2.2‖).trans htail
    have hu : ‖p.2.2.2‖ ≤ ‖p‖ :=
      (le_max_right ‖p.2.2.1‖ ‖p.2.2.2‖).trans hyu
    have h3 : (1 : ℝ) ≤ 3 := by norm_num
    refine (ContinuousMap.norm_le _ (mul_nonneg (zero_le_one.trans h3) (norm_nonneg p))).2 ?_
    intro r
    change max ‖p.1 + (r : ℝ) * (p.2.1 - p.1)‖ ‖p.2.2.2 r‖ ≤ 3 * ‖p‖
    apply max_le
    · have hr : ‖(r : ℝ)‖ ≤ 1 := by
        rw [Real.norm_of_nonneg r.property.1]
        exact r.property.2
      have hd : ‖p.2.1 - p.1‖ ≤ ‖p‖ + ‖p‖ :=
        (norm_sub_le p.2.1 p.1).trans (add_le_add ht hs)
      calc
        _ ≤ ‖p.1‖ + ‖(r : ℝ) * (p.2.1 - p.1)‖ := norm_add_le _ _
        _ ≤ ‖p‖ + 1 * (‖p‖ + ‖p‖) :=
          add_le_add hs ((norm_mul_le _ _).trans
            (mul_le_mul hr hd (norm_nonneg _) zero_le_one))
        _ = 3 * ‖p‖ := by ring
    · exact ((p.2.2.2.norm_coe_le_norm r).trans hu).trans
        (le_mul_of_one_le_left (norm_nonneg p) h3))

def fixedPath : E →L[ℝ] C(Time, E) :=
  LinearMap.mkContinuous
    { toFun := fun y => ⟨fun _ => y, continuous_const⟩
      map_add' := fun _ _ => ContinuousMap.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousMap.ext fun _ => rfl }
    1 (by
      intro y
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg y)).2 fun _ => le_rfl)

def primitivePath [CompleteSpace E] (v : C(Time, E)) : C(Time, E) := by
  refine ⟨fun q => (∫ r in (0 : ℝ)..(q : ℝ), v (clipTime r)), ?_⟩
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun r => v (clipTime r)) volume a b :=
    fun a b => (v.continuous.comp clipTime_continuous).intervalIntegrable a b
  exact (intervalIntegral.continuous_primitive hi 0).comp continuous_subtype_val

variable [FiniteDimensional ℝ E]

-- Integration from zero to the variable upper endpoint has operator
-- norm at most one for the supremum norm on the unit interval.
def primitiveOp : C(Time, E) →L[ℝ] C(Time, E) := by
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let L : C(Time, E) →ₗ[ℝ] C(Time, E) :=
    { toFun := primitivePath
      map_add' := by
        intro v w
        apply ContinuousMap.ext
        intro q
        change (∫ r in (0 : ℝ)..(q : ℝ), v (clipTime r) + w (clipTime r)) =
          (∫ r in (0 : ℝ)..(q : ℝ), v (clipTime r)) +
          (∫ r in (0 : ℝ)..(q : ℝ), w (clipTime r))
        exact intervalIntegral.integral_add
          ((v.continuous.comp clipTime_continuous).intervalIntegrable _ _)
          ((w.continuous.comp clipTime_continuous).intervalIntegrable _ _)
      map_smul' := by
        intro a v
        apply ContinuousMap.ext
        intro q
        change (∫ r in (0 : ℝ)..(q : ℝ), a • v (clipTime r)) =
          a • (∫ r in (0 : ℝ)..(q : ℝ), v (clipTime r))
        rw [intervalIntegral.integral_smul] }
  refine L.mkContinuous 1 ?_
  intro v
  rw [one_mul]
  refine (ContinuousMap.norm_le _ (norm_nonneg v)).2 ?_
  intro q
  change ‖∫ r in (0 : ℝ)..(q : ℝ), v (clipTime r)‖ ≤ ‖v‖
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun r _ => v.norm_coe_le_norm (clipTime r))) ?_
  simpa only [sub_zero, abs_of_nonneg q.property.1, mul_comm] using
    (mul_le_of_le_one_right (norm_nonneg v) q.property.2)

def rescaledPicard (F : ℝ × E → E) (p : Args E) : C(Time, E) :=
  fixedPath p.2.2.1 + (p.2.1 - p.1) • primitiveOp (composePath F (curveMap p))

theorem rescaledPicard_apply {Ω : Set (ℝ × E)} {F : ℝ × E → E}
    (hF : ContDiffOn ℝ ∞ F Ω) {s t : ℝ} {y : E} {v : C(Time, E)}
    (hp : (s, t, y, v) ∈ picardDomain Ω) (q : Time) :
    rescaledPicard F (s, t, y, v) q =
      y + (t - s) • (∫ r in (0 : ℝ)..(q : ℝ), F (s + r * (t - s), v (clipTime r))) := by
  have hcurve : curveMap (s, t, y, v) ∈ pathsIn Ω := hp
  change y + (t - s) • (∫ r in (0 : ℝ)..(q : ℝ),
    composePath F (curveMap (s, t, y, v)) (clipTime r)) =
    y + (t - s) • (∫ r in (0 : ℝ)..(q : ℝ), F (s + r * (t - s), v (clipTime r)))
  refine congrArg (fun z : E => y + (t - s) • z) ?_
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le q.property.1] at hr
  have hx : (clipTime r : ℝ) = r :=
    clipTime_of_mem ⟨hr.1, hr.2.trans q.property.2⟩
  change composePath F (curveMap (s, t, y, v)) (clipTime r) =
    F (s + r * (t - s), v (clipTime r))
  rw [composePath_apply hF.continuousOn hcurve (clipTime r)]
  change F (s + (clipTime r : ℝ) * (t - s), v (clipTime r)) =
    F (s + r * (t - s), v (clipTime r))
  rw [hx]

theorem rescaledPicard_contDiffOn {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    {F : ℝ × E → E} (hF : ContDiffOn ℝ ∞ F Ω) :
    ContDiffOn ℝ ∞ (rescaledPicard F) (picardDomain Ω) := by
  have hm : Set.MapsTo (curveMap (E := E)) (picardDomain Ω) (pathsIn Ω) :=
    fun _ hp => hp
  have hpath : ContDiffOn ℝ ∞
      (fun p : Args E => composePath F (curveMap p)) (picardDomain Ω) :=
    (composePath_contDiffOn hΩ hF).comp (curveMap (E := E)).contDiff.contDiffOn hm
  have hi : ContDiffOn ℝ ∞ (primitiveOp (E := E)) Set.univ :=
    (primitiveOp (E := E)).contDiff.contDiffOn
  have hIntegral := hi.comp hpath (fun _ _ => Set.mem_univ _)
  have hy : ContDiff ℝ ∞ (fun p : Args E => p.2.2.1) := contDiff_snd.snd.fst
  have ht : ContDiff ℝ ∞ (fun p : Args E => p.2.1 - p.1) :=
    contDiff_snd.fst.sub contDiff_fst
  exact ((fixedPath (E := E)).contDiff.comp hy).contDiffOn.add
    (ht.contDiffOn.smul hIntegral)

end SegmentPicard

open SegmentPicard

/-- Smoothness of the rescaled Picard map on its full admissible open
set, its integral formula, and the vanishing path derivative on the
diagonal. The factor t - s makes the path-variable slice independent
of the path when the two endpoint times agree. -/
theorem smoothSegmentPicardMap {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Set (ℝ × E)) (hΩ : IsOpen Ω)
    (F : ℝ × E → E) (hF : ContDiffOn ℝ ∞ F Ω) :
    IsOpen (picardDomain Ω) ∧
    ContDiffOn ℝ ∞ (rescaledPicard F) (picardDomain Ω) ∧
    (∀ (s t : ℝ) (y : E) (v : C(Time, E)), (s, t, y, v) ∈ picardDomain Ω →
      ∀ q : Time, rescaledPicard F (s, t, y, v) q =
        y + (t - s) • (∫ r in (0 : ℝ)..(q : ℝ), F (s + r * (t - s), v (clipTime r)))) ∧
    (∀ (s t : ℝ) (y : E) (v : C(Time, E)), (s, t, y, v) ∈ picardDomain Ω → s = t →
      HasFDerivAt (fun w : C(Time, E) => rescaledPicard F (s, t, y, w))
        (0 : C(Time, E) →L[ℝ] C(Time, E)) v ∧
      fderiv ℝ (fun w : C(Time, E) => rescaledPicard F (s, t, y, w)) v = 0) := by
  refine ⟨?_, rescaledPicard_contDiffOn hΩ hF, ?_, ?_⟩
  · exact (pathsIn_open hΩ).preimage (curveMap (E := E)).continuous
  · intro s t y v hp q
    exact rescaledPicard_apply hF hp q
  · intro s t y v _ hst
    subst t
    have h : HasFDerivAt (fun w : C(Time, E) => rescaledPicard F (s, s, y, w))
        (0 : C(Time, E) →L[ℝ] C(Time, E)) v := by
      simp only [rescaledPicard, sub_self, zero_smul, add_zero]
      apply hasFDerivAt_const
    exact ⟨h, h.fderiv⟩

end NzLean.HolomorphicConnections

end
