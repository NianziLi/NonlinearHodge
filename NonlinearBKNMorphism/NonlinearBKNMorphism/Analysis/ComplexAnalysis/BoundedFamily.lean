import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-! # Smooth families with locally uniform compact support

Differentiation with respect to a finite-dimensional parameter commutes
with passage to the space of bounded continuous functions in the remaining
variable. The compact set containing the supports may vary locally.
-/

noncomputable section

open Filter Set Metric
open scoped BoundedContinuousFunction Topology ContDiff

namespace NonlinearBKNMorphism.Dolbeault

variable {P E B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Joint smoothness, with one compact set controlling the supports
throughout some neighborhood of each parameter. -/
structure SmoothFamily (f : P → E → B) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry f)
  compact : ∀ p : P, ∃ K : Set E, IsCompact K ∧
    ∀ᶠ q in 𝓝 p, Function.support (f q) ⊆ K

namespace SmoothFamily

variable {f : P → E → B} (h : SmoothFamily f)

theorem of_compact {K : Set E} (hs : ContDiff ℝ ∞ (Function.uncurry f))
    (hk : IsCompact K) (hf : ∀ p, Function.support (f p) ⊆ K) : SmoothFamily f :=
  ⟨hs, fun _ => ⟨K, hk, Eventually.of_forall hf⟩⟩

include h in
private theorem continuous_slice (p : P) : Continuous (f p) :=
  h.smooth.continuous.comp (continuous_const.prodMk continuous_id)

/-- Each slice of the family, bundled with the supremum norm. -/
def lift (p : P) : E →ᵇ B where
  toFun := f p
  continuous_toFun := h.continuous_slice p
  map_bounded' := by
    obtain ⟨K,hK,hp⟩ := h.compact p
    apply Metric.isBounded_range_iff.mp
    apply ((hK.image (h.continuous_slice p)).insert (0:B)).isBounded.subset
    rintro _ ⟨x,rfl⟩
    by_cases hx : f p x = 0
    · exact Or.inl hx
    · exact Or.inr ⟨x,hp.self_of_nhds hx,rfl⟩

@[simp] theorem lift_apply (p : P) (x : E) : h.lift p x = f p x := rfl

theorem continuous_lift : Continuous h.lift := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨K,hK,hp⟩ := h.compact p
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let G : P → C(↥K,B) := fun q =>
    ⟨fun x => f q x.val, (h.continuous_slice q).comp continuous_subtype_val⟩
  have hG : Continuous G := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact h.smooth.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hm := (Metric.continuousAt_iff (f := G) (a := p)).mp hG.continuousAt ε hε
  obtain ⟨δ,hδ,hd⟩ := hm
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hp
  refine ⟨min δ r, lt_min hδ hr, ?_⟩
  intro q hq
  have hu : Function.support (f q) ⊆ K := hs (lt_min_iff.mp hq).2
  have hb : dist (G q) (G p) < ε := hd (lt_min_iff.mp hq).1
  apply lt_of_le_of_lt _ hb
  rw [dist_eq_norm, dist_eq_norm]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro x
  by_cases hx : x ∈ K
  · exact (G q - G p).norm_coe_le_norm ⟨x,hx⟩
  · have hp0 : f p x = 0 := by_contra fun hn => hx (hp.self_of_nhds hn)
    have hq0 : f q x = 0 := by_contra fun hn => hx (hu hn)
    change ‖f q x - f p x‖ ≤ _
    simpa only [hp0,hq0,sub_zero,norm_zero] using norm_nonneg (G q - G p)

/-- The family of partial derivatives in the parameter. -/
def partialD (f : P → E → B) (p : P) (x : E) : P →L[ℝ] B :=
  fderiv ℝ (fun q => f q x) p

include h in
private theorem hasPartial (p : P) (x : E) :
    HasFDerivAt (fun q => f q x)
      ((fderiv ℝ (Function.uncurry f) (p,x)).comp (ContinuousLinearMap.inl ℝ P E)) p :=
  (h.smooth.differentiable (by simp) (p,x)).hasFDerivAt.comp p
    (f := fun q => (q,x)) (hasFDerivAt_prodMk_left (𝕜 := ℝ) p x)

include h in
theorem derivative : SmoothFamily (partialD f) := by
  constructor
  · have he : Function.uncurry (partialD f) =
        (fun y => (fderiv ℝ (Function.uncurry f) y).comp (ContinuousLinearMap.inl ℝ P E)) :=
      funext fun y => (h.hasPartial y.1 y.2).fderiv
    rw [he]
    exact (h.smooth.fderiv_right (by simp)).clm_comp contDiff_const
  · intro p
    obtain ⟨K,hK,hp⟩ := h.compact p
    refine ⟨K,hK,?_⟩
    filter_upwards [hp.eventually_nhds] with q hq
    intro x hx
    by_contra hKx
    have he : (fun s => f s x) =ᶠ[𝓝 q] (fun _ : P => (0:B)) := by
      filter_upwards [hq] with s hs
      exact by_contra fun hn => hKx (hs hn)
    apply hx
    rw [partialD, he.fderiv_eq, fderiv_const_apply]

/-- Apply the pointwise derivative to a direction in the parameter space. -/
private def evaluateD (D : E →ᵇ (P →L[ℝ] B)) : P →L[ℝ] (E →ᵇ B) :=
  LinearMap.mkContinuous
    { toFun := fun v => (ContinuousLinearMap.apply ℝ B v).compLeftContinuousBounded E D
      map_add' := fun v w => by
        ext x
        exact map_add (D x) v w
      map_smul' := fun a v => by
        ext x
        exact map_smul (D x) a v } ‖D‖ (fun v => by
      apply (BoundedContinuousFunction.norm_le
        (mul_nonneg (norm_nonneg D) (norm_nonneg v))).mpr
      intro x
      exact ((D x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (D.norm_coe_le_norm x) (norm_nonneg v)))

private theorem hasFDerivAt_lift (p : P) :
    HasFDerivAt h.lift (evaluateD (h.derivative.lift p)) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let D := h.derivative.lift
  obtain ⟨r,hr,hs⟩ := (Metric.continuousAt_iff (f := D) (a := p)).mp
    h.derivative.continuous_lift.continuousAt ε hε
  filter_upwards [ball_mem_nhds p hr] with q hq
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg (q - p)))).mpr
  intro x
  change ‖f q x - f p x - D p x (q - p)‖ ≤ ε * ‖q - p‖
  apply (convex_ball p r).norm_image_sub_le_of_norm_fderiv_le'
    (f := fun s => f s x) (𝕜 := ℝ) (fun s _ => (h.hasPartial s x).differentiableAt)
    _ (mem_ball_self hr) hq
  intro s hsp
  exact ((D s - D p).norm_coe_le_norm x).trans
    (by rw [← dist_eq_norm]; exact (hs hsp).le)

theorem differentiable_lift : Differentiable ℝ h.lift :=
  fun p => (h.hasFDerivAt_lift p).differentiableAt

/-- Evaluation at a point commutes with real differentiation in the parameter. -/
theorem fderiv_lift (p v : P) (x : E) :
    fderiv ℝ h.lift p v x = fderiv ℝ (fun q => f q x) p v := by
  rw [(h.hasFDerivAt_lift p).fderiv]
  rfl

include h in
private theorem directional (v : P) : SmoothFamily (fun p x => partialD f p x v) := by
  constructor
  · exact h.derivative.smooth.clm_apply contDiff_const
  · intro p
    obtain ⟨K,hK,hp⟩ := h.derivative.compact p
    refine ⟨K,hK,?_⟩
    filter_upwards [hp] with q hq
    intro x hx
    apply hq
    intro he
    exact hx (by change partialD f q x v = 0; rw [he]; rfl)

/-- Joint smoothness lifts to smoothness in the uniform norm. The induction
uses directional derivatives, so all three spaces have independent universes. -/
theorem contDiff_lift [FiniteDimensional ℝ P] : ContDiff ℝ ∞ h.lift := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f with
  | zero => exact contDiff_zero.mpr h.continuous_lift
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨h.differentiable_lift, by simp, ?_⟩
    intro v
    have he : (fun p => fderiv ℝ h.lift p v) = (h.directional v).lift := by
      funext p
      apply BoundedContinuousFunction.ext
      exact fun x => h.fderiv_lift p v x
    rw [he]
    exact ih (h.directional v)

end SmoothFamily

/-- A compact cutoff translated by the complex parameter has supports
contained locally in a single larger closed ball. -/
theorem smoothFamily_translate {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (χ : ℂ → ℝ) (A : ℂ × W → B)
    (hχ : ContDiff ℝ ∞ χ) (hs : Function.support χ ⊆ closedBall 0 2)
    (hA : ContDiff ℝ ∞ A) :
    SmoothFamily (fun p : ℂ × W => fun z : ℂ => χ (z + p.1) • A (z + p.1,p.2)) := by
  constructor
  · change ContDiff ℝ ∞ (fun y : (ℂ × W) × ℂ =>
      χ (y.2 + y.1.1) • A (y.2 + y.1.1,y.1.2))
    fun_prop
  · intro p
    refine ⟨closedBall 0 (3 + ‖p.1‖), isCompact_closedBall _ _, ?_⟩
    filter_upwards [ball_mem_nhds p zero_lt_one] with q hq
    intro z hz
    have hn : χ (z + q.1) ≠ 0 := by
      intro he
      apply hz
      simp only [he, zero_smul]
    have h₁ := mem_closedBall_zero_iff.mp (hs hn)
    have h₂ : ‖q.1 - p.1‖ < 1 := by
      rw [← dist_eq_norm]
      exact lt_of_le_of_lt (le_max_left _ _) hq
    apply mem_closedBall_zero_iff.mpr
    calc
      ‖z‖ = ‖z + q.1 - q.1‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖z + q.1‖ + ‖q.1‖ := norm_sub_le _ _
      _ ≤ 3 + ‖p.1‖ := by linarith [norm_sub_norm_le q.1 p.1]

end NonlinearBKNMorphism.Dolbeault
