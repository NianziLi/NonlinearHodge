import ComplexFiberBundle.Geometry.Twisting.TwistedLiftAffineSpace
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
Li–Sheng, Connections, metrics and Higgs fields on complex fiber bundles,
arXiv 2602.13838v3, §6.1, Proposition 6.9.

We use the bundle, quotient Dolbeault operator, vertical complex tangent
and solution space of Lemma 6.8. We check the two components of real
translation, identify the local vertical tests with arbitrary smooth
vertical antiholomorphic germs, and prove the rules for basic weights.
-/

namespace ComplexFiberBundle.Geometry.Twisting.TwistedLifts.LiftConstruction

noncomputable section

open Filter TopologicalSpace
open scoped Manifold ContDiff Topology BigOperators
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u v w z

abbrev Family (B F : Type u) (X : Type v)
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := X → B →ₗ[ℝ] (B × F)

section Coordinates

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

abbrev center (a : M) : E := (chartAt E a) a

abbrev back (a : M) : E → M := (chartAt E a).symm

theorem back_center (a : M) : back E a (center E a) = a :=
  (chartAt E a).left_inv (mem_chart_source E a)

theorem back_tendsto (a : M) : Tendsto (back E a) (𝓝 (center E a)) (𝓝 a) := by
  have h : Tendsto (back E a) (𝓝 (center E a)) (𝓝 (back E a (center E a))) :=
    (chartAt E a).symm.continuousAt ((chartAt E a).map_source (mem_chart_source E a))
  rwa [back_center] at h

end Coordinates

variable {B F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × F) X] [IsManifold 𝓘(ℝ, B × F) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  (P : ComplexFiberBundleOver B F X S Y) (H : Dolbeault P)
  (g : VerticalMetric P)

theorem chartD_at_center (a : X) (v : B × F) : chartD B F a a v = v := by
  have h := chartPush_pull ℝ (B × F) a a (mem_chart_source (B × F) a) v
  rw [chartPull_self] at h
  exact h

theorem transport_center (a : X) (v : B × F) :
    chartTransport a (center (B × F) a) v = v := by
  change chartD B F a (back (B × F) a (center (B × F) a)) v = v
  rw [back_center]
  exact chartD_at_center a v

theorem coords_center (a : X) (R : X → B × F) :
    fieldCoords a R (center (B × F) a) = R a := by
  change chartTransport a (center (B × F) a)
    (R (back (B × F) a (center (B × F) a))) = R a
  rw [transport_center, back_center]

/-- The inverse differential of the preferred holomorphic chart is
identity in its own tangent frame at the center. -/
theorem frame_value_at_center (s : S) (b : B) :
    baseFrame (B := B) s s b = b := by
  have h := chartPush_pull ℂ B s s (mem_chart_source B s)
    (baseFrame (B := B) s s b)
  rw [chartPull_self] at h
  exact h.symm.trans (chartPush_pull ℂ B s s (mem_chart_source B s) b)

/-- The sampled field extends the prescribed value using the actual
complex differential of the inverse base chart. -/
theorem sample_in_chart (L : Family B F X) (a : X) (b : B) :
    sample P.f L a b a = L a b ∧
    ∀ y : X, sample P.f L a b y = L y
      (mfderiv 𝓘(ℂ, B) 𝓘(ℂ, B)
        (fun q : B => (chartAt B (P.f a)).symm q)
        ((chartAt B (P.f a)) (P.f y)) b) := by
  exact ⟨congrArg (L a) (frame_value_at_center (P.f a) b), fun _ => rfl⟩

theorem in_charts (a : X) :
    ∀ᶠ q in 𝓝 (center (B × F) a),
      q ∈ (chartAt (B × F) a).target ∧
      P.f (back (B × F) a q) ∈ (chartAt B (P.f a)).source := by
  let c := chartAt (B × F) a
  have hb : ∀ᶠ q in 𝓝 (center (B × F) a),
      P.f (back (B × F) a q) ∈ (chartAt B (P.f a)).source := by
    first
    | exact near_base_chart P a
    | exact ((P.smooth a).continuousAt.tendsto.comp (back_tendsto (B × F) a))
        ((chartAt B (P.f a)).open_source.mem_nhds (mem_chart_source B _))
  filter_upwards [c.open_target.mem_nhds (c.map_source (mem_chart_source _ a)), hb]
    with q hq ht
  exact ⟨hq, ht⟩

theorem projection_derivative (a : X) (v : B × F) :
    fderiv ℝ (baseCoords P a) (center (B × F) a) v = baseDifferential P a v := by
  have h := baseCoords_deriv P a a (mem_chart_source (B × F) a)
    (mem_chart_source B (P.f a)) v
  rw [chartD_at_center] at h
  have k := chartPush_pull ℂ B (P.f a) (P.f a) (mem_chart_source B (P.f a))
    (baseDifferential P a v)
  rw [chartPull_self] at k
  exact h.trans k

/-- For a vertical complex-linear form d the real displacement has
values v and Jv on b and ib. The plus pair changes by an element of
T01, whereas the minus pair changes by exactly d(b) in T10. -/
theorem translated_components (L : Family B F X)
    (d : (x : X) → B →ₗ[ℂ] ↥(P.T10 x)) (x : X) (b : B) :
    barClass P x ((L + displacement P d) x b)
      ((L + displacement P d) x (Complex.I • b)) =
        barClass P x (L x b) (L x (Complex.I • b)) ∧
    pairAt x ((L + displacement P d) x b)
      (-((L + displacement P d) x (Complex.I • b))) =
        pairAt x (L x b) (-(L x (Complex.I • b))) + (d x b).val := by
  let v := realPart P x (d x b)
  have hg : (d x b).val = pairAt x (inc P x v) (-(inc P x (P.J x v))) := by
    have he : ∃ u : Fiber P x,
        (d x b).val = vec u.val ((-(P.J x)) u).val := (d x b).property
    obtain ⟨u, hu⟩ := he
    have hv : v = u := by
      apply Subtype.ext
      exact congrArg vr hu
    rw [hv]
    exact hu
  have h₁ : (L + displacement P d) x b = L x b + inc P x v := rfl
  have h₂ : (L + displacement P d) x (Complex.I • b) =
      L x (Complex.I • b) + inc P x (P.J x v) := by
    change L x (Complex.I • b) + inc P x (realPart P x (d x (Complex.I • b))) = _
    rw [map_smul (d x), realPart_I]
  rw [h₁, h₂]
  constructor
  · apply (barClass_eq P x _ _ _ _).mpr
    refine ⟨v, ?_, ?_⟩ <;> abel
  · have hn : -(L x (Complex.I • b) + inc P x (P.J x v)) =
        -(L x (Complex.I • b)) + -(inc P x (P.J x v)) := by abel
    rw [hn, hg] <;> rfl

def BaseRegular (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    {S : Type w} [TopologicalSpace S] [ChartedSpace B S] (s : S) (k : S → ℝ) : Prop :=
  ContDiffAt ℝ ∞ (fun q => k (back B s q)) (center B s)

/-- A smooth weight whose differential annihilates all vertical vectors. -/
structure BasicAt (a : X) (w : X → ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ (fun q => w (back (B × F) a q)) (center (B × F) a)
  vertical : ∀ v : Fiber P a,
    fderiv ℝ (fun q => w (back (B × F) a q)) (center (B × F) a) (inc P a v) = 0

theorem basic_pullback {a : X} {k : S → ℝ} (hk : BaseRegular B (P.f a) k) :
    BasicAt P a (fun x => k (P.f x)) := by
  let r := fun q => k (back B (P.f a) q)
  have he : (fun q => k (P.f (back (B × F) a q))) =ᶠ[𝓝 (center (B × F) a)]
      r ∘ baseCoords P a := by
    filter_upwards [in_charts P a] with q hq
    exact congrArg k ((chartAt B (P.f a)).left_inv hq.2).symm
  have hr : ContDiffAt ℝ ∞ r (baseCoords P a (center (B × F) a)) := by
    change ContDiffAt ℝ ∞ r
      ((chartAt B (P.f a)) (P.f (back (B × F) a (center (B × F) a))))
    rw [back_center]
    exact hk
  have hs : ContDiffAt ℝ ∞ (baseCoords P a) (center (B × F) a) :=
    baseCoords_smooth P a
  refine ⟨(hr.comp _ hs).congr_of_eventuallyEq he, ?_⟩
  intro v
  rw [he.fderiv_eq, fderiv_comp _ (hr.differentiableAt (by simp))
    (hs.differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    projection_derivative P a]
  have hv : baseDifferential P a (inc P a v) = 0 := v.property
  rw [hv, map_zero]

private theorem coords_weight (a : X) (w : X → ℝ) (R : X → B × F) :
    fieldCoords a (fun x => w x • R x) =
      fun q => w (back (B × F) a q) • fieldCoords a R q := by
  funext q
  exact map_smul (chartTransport a q) _ _

theorem regular_weight {a : X} {w : X → ℝ} {R : X → B × F}
    (hw : BasicAt P a w) (hr : RegularAt a R) :
    RegularAt a (fun x => w x • R x) := by
  unfold RegularAt
  rw [coords_weight]
  exact hw.smooth.smul hr

theorem regular_add {a : X} {R T : X → B × F}
    (hr : RegularAt a R) (ht : RegularAt a T) : RegularAt a (R + T) := by
  have he : fieldCoords a (R + T) = fieldCoords a R + fieldCoords a T := by
    funext q
    exact map_add (chartTransport a q) _ _
  unfold RegularAt at hr ht ⊢
  rw [he]
  exact hr.add ht

theorem tangent_add {a : X} {R T : X → B × F}
    (hr : RegularAt a R) (ht : RegularAt a T) (V : X → B × F) :
    tangentBracket a (R + T) V = tangentBracket a R V + tangentBracket a T V := by
  unfold tangentBracket
  rw [fieldD_add hr ht]
  simp only [Pi.add_apply, ContinuousLinearMap.add_apply, map_add]
  abel

theorem tangent_zero (a : X) (V : X → B × F) :
    tangentBracket a (0 : X → B × F) V = 0 := by
  have hz := regular_zero (B := B) (F := F) a
  have h := tangent_add hz hz V
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem tangent_weight {a : X} {w : X → ℝ} {R : X → B × F}
    (hw : BasicAt P a w) (hr : RegularAt a R) (U : ∀ x, Fiber P x) :
    tangentBracket a (fun x => w x • R x) (verticalField P U) =
      w a • tangentBracket a R (verticalField P U) := by
  have hd : fieldD a (fun x => w x • R x) (inc P a (U a)) =
      w a • fieldD a R (inc P a (U a)) := by
    have hR : ContDiffAt ℝ ∞ (fieldCoords a R) (center (B × F) a) := hr
    have h := (hw.smooth.differentiableAt (by simp)).hasFDerivAt.smul
      (hR.differentiableAt (by simp)).hasFDerivAt
    have he := congrArg (fun L : (B × F) →L[ℝ] (B × F) => L (inc P a (U a)))
      h.fderiv
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, hw.vertical (U a), zero_smul,
      add_zero, zero_add, back_center] at he
    unfold fieldD
    rw [coords_weight]
    exact he
  change fieldD a (verticalField P U) (w a • R a) -
      fieldD a (fun x => w x • R x) (inc P a (U a)) =
    w a • (fieldD a (verticalField P U) (R a) - fieldD a R (inc P a (U a)))
  rw [hd, map_smul, smul_sub]

def omegaValue (a : X) (v w : Fiber P a) : ℝ := g a (P.J a v) w

/-- The metric expression in RelativeKoszulBrackets is the Lie
derivative of the fundamental form. -/
theorem lie_formula
    (hsym : ∀ a (v w : Fiber P a), g a v w = g a w v)
    (hJ : ∀ a (v w : Fiber P a), g a (P.J a v) w = -g a v (P.J a w))
    (a : X) (R : X → B × F) (U W : ∀ x, Fiber P x) :
    lieOmega P H g a R U W =
      fderiv ℝ (metricEntry P g a (turn P U) W) (center (B × F) a) (R a) -
        omegaValue P g a (br P H a R U) (W a) -
        omegaValue P g a (U a) (br P H a R W) := by
  change dg P g a R (turn P U) W +
      g a (br P H a R U) (P.J a (W a)) -
      g a (br P H a R W) (P.J a (U a)) =
    dg P g a R (turn P U) W -
      g a (P.J a (br P H a R U)) (W a) -
      g a (P.J a (U a)) (br P H a R W)
  rw [hJ a (br P H a R U) (W a),
    hsym a (br P H a R W) (P.J a (U a)), sub_neg_eq_add]

theorem lie_weight {a : X} {w : X → ℝ} {R : X → B × F}
    (hw : BasicAt P a w) (hr : RegularAt a R) (U W : ∀ x, Fiber P x) :
    lieOmega P H g a (fun x => w x • R x) U W = w a * lieOmega P H g a R U W := by
  have hb (V : ∀ x, Fiber P x) :
      br P H a (fun x => w x • R x) V = w a • br P H a R V := by
    change project P H a (tangentBracket a (fun x => w x • R x) (verticalField P V)) =
      w a • project P H a (tangentBracket a R (verticalField P V))
    rw [tangent_weight P hw hr, map_smul]
  unfold lieOmega dg
  rw [hb U, hb W]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] <;> ring

/-- Real and imaginary parts of the bracket of R-iT with U+iJU.
Both equations include verticality. -/
def BracketTest (a : X) (R T : X → B × F) (U : ∀ x, Fiber P x) : Prop :=
  ∃ v : Fiber P a,
    tangentBracket a R (verticalField P U) +
      tangentBracket a T (verticalField P (turn P U)) = inc P a v ∧
    tangentBracket a R (verticalField P (turn P U)) -
      tangentBracket a T (verticalField P U) = inc P a (P.J a v)

theorem lift_test_iff (a : X) (R T : X → B × F) (U : ∀ x, Fiber P x) :
    liftBracket P a R T U ∈ P.T01 a ↔ BracketTest P a R T U := by
  let p := tangentBracket a R (verticalField P U) +
    tangentBracket a T (verticalField P (turn P U))
  let q := tangentBracket a R (verticalField P (turn P U)) -
    tangentBracket a T (verticalField P U)
  change (∃ v : Fiber P a, pairAt a p q = vec v.val (P.J a v).val) ↔
    ∃ v : Fiber P a, p = inc P a v ∧ q = inc P a (P.J a v)
  constructor
  · rintro ⟨v, h⟩
    exact ⟨v, congrArg vr h, congrArg vi h⟩
  · rintro ⟨v, hp, hq⟩
    rw [hp, hq]
    exact ⟨v, rfl⟩

theorem test_add {a : X} {R T A D : X → B × F} {U : ∀ x, Fiber P x}
    (hr : RegularAt a R) (ht : RegularAt a T)
    (ha : RegularAt a A) (hd : RegularAt a D)
    (h : BracketTest P a R T U) (k : BracketTest P a A D U) :
    BracketTest P a (R + A) (T + D) U := by
  obtain ⟨v, hv, hv'⟩ := h
  obtain ⟨w, hw, hw'⟩ := k
  refine ⟨v + w, ?_, ?_⟩
  · rw [tangent_add hr ha, tangent_add ht hd, map_add, ← hv, ← hw]
    abel
  · rw [tangent_add hr ha, tangent_add ht hd, map_add (P.J a),
      map_add (inc P a), ← hv', ← hw']
    abel

theorem test_weight {a : X} {w : X → ℝ} {R T : X → B × F}
    {U : ∀ x, Fiber P x} (hw : BasicAt P a w) (hr : RegularAt a R)
    (ht : RegularAt a T) (h : BracketTest P a R T U) :
    BracketTest P a (fun x => w x • R x) (fun x => w x • T x) U := by
  obtain ⟨v, hv, hv'⟩ := h
  refine ⟨w a • v, ?_, ?_⟩
  · rw [tangent_weight P hw hr, tangent_weight P hw ht, ← smul_add, hv, map_smul]
  · rw [tangent_weight P hw hr, tangent_weight P hw ht, ← smul_sub, hv',
      map_smul (P.J a), map_smul (inc P a)]

/-- Homogeneous affine constraints for the original and translated
families. The scalar r records the weight of their Dolbeault component. -/
structure GoodAt (a : X) (r : ℝ) (L M : Family B F X) : Prop where
  smooth : ∀ b, RegularAt a (sample P.f L a b)
  translated : ∀ b, RegularAt a (sample P.f M a b)
  bar : ∀ b, barClass P a (L a b) (L a (Complex.I • b)) = H.op a (r • b)
  symplectic : ∀ b U W, VRegular P a U → VRegular P a W →
    lieOmega P H g a (sample P.f L a b) U W = 0
  lifting : ∀ b U, VRegular P a U → BracketTest P a
    (sample P.f M a b) (sample P.f M a (Complex.I • b)) U

theorem class_add (a : X) (p q r t : B × F) :
    barClass P a (p + r) (q + t) = barClass P a p q + barClass P a r t := rfl

theorem lie_zero (a : X) (U W : ∀ x, Fiber P x) :
    lieOmega P H g a 0 U W = 0 := by
  have hz := regular_zero (B := B) (F := F) a
  have h := lieOmega_add P H g a 0 0 U W hz hz
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem good_zero (a : X) : GoodAt P H g a 0 0 0 := by
  have hz := regular_zero (B := B) (F := F) a
  refine ⟨fun _ => hz, fun _ => hz, ?_, ?_, ?_⟩
  · intro b
    obtain ⟨R, T, O, _, ha, h⟩ := H.smooth a
    rw [zero_smul, ← (h a ha 0).1, map_zero, map_zero] <;> rfl
  · intro b U W _ _
    exact lie_zero P H g a U W
  · intro b U _
    change BracketTest P a 0 0 U
    refine ⟨0, ?_, ?_⟩ <;> simp only [tangent_zero, map_zero, add_zero, sub_zero]

theorem good_add {a : X} {r s : ℝ} {L M K N : Family B F X}
    (h : GoodAt P H g a r L M) (k : GoodAt P H g a s K N) :
    GoodAt P H g a (r + s) (L + K) (M + N) := by
  refine ⟨fun b => regular_add (h.smooth b) (k.smooth b),
    fun b => regular_add (h.translated b) (k.translated b), ?_, ?_, ?_⟩
  · intro b
    obtain ⟨R, T, O, _, ha, rep⟩ := H.smooth a
    change barClass P a (L a b + K a b)
      (L a (Complex.I • b) + K a (Complex.I • b)) = _
    rw [class_add, h.bar, k.bar, add_smul,
      ← (rep a ha (r • b)).1, ← (rep a ha (s • b)).1,
      ← (rep a ha (r • b + s • b)).1, map_add, map_add, class_add]
  · intro b U W hu hw
    rw [sample_add, lieOmega_add P H g a _ _ U W (h.smooth b) (k.smooth b),
      h.symplectic b U W hu hw, k.symplectic b U W hu hw, add_zero]
  · intro b U hu
    exact test_add P (h.translated b) (h.translated (Complex.I • b))
      (k.translated b) (k.translated (Complex.I • b))
      (h.lifting b U hu) (k.lifting b U hu)

def scaleFamily (w : X → ℝ) (L : Family B F X) : Family B F X :=
  fun x => w x • L x

theorem good_scale {a : X} {w : X → ℝ} {L M : Family B F X}
    (hw : BasicAt P a w) (h : GoodAt P H g a 1 L M) :
    GoodAt P H g a (w a) (scaleFamily w L) (scaleFamily w M) := by
  refine ⟨fun b => regular_weight P hw (h.smooth b),
    fun b => regular_weight P hw (h.translated b), ?_, ?_, ?_⟩
  · intro b
    change barClass P a (w a • L a b) (w a • L a (Complex.I • b)) = _
    rw [← map_smul (L a) (w a) b, ← map_smul (L a) (w a) (Complex.I • b),
      smul_comm (w a) Complex.I b]
    simpa only [one_smul] using h.bar (w a • b)
  · intro b U W hu hw'
    exact (lie_weight P H g hw (h.smooth b) U W).trans (by
      rw [h.symplectic b U W hu hw', mul_zero])
  · intro b U hu
    exact test_weight P hw (h.translated b) (h.translated (Complex.I • b))
      (h.lifting b U hu)

private theorem coords_germ {a : X} {R T : X → B × F}
    (h : R =ᶠ[𝓝 a] T) :
    fieldCoords a R =ᶠ[𝓝 (center (B × F) a)] fieldCoords a T := by
  filter_upwards [(back_tendsto (B × F) a).eventually h] with q hq
  exact congrArg (chartTransport a q) hq

private theorem regular_germ {a : X} {R T : X → B × F}
    (h : R =ᶠ[𝓝 a] T) (ht : RegularAt a T) : RegularAt a R := by
  unfold RegularAt at ht ⊢
  exact ht.congr_of_eventuallyEq (coords_germ h)

private theorem tangent_germ {a : X} {R T : X → B × F}
    (h : R =ᶠ[𝓝 a] T) (V : X → B × F) :
    tangentBracket a R V = tangentBracket a T V := by
  have hd : fieldD a R = fieldD a T := (coords_germ h).fderiv_eq
  unfold tangentBracket
  rw [hd, h.eq_of_nhds]

private theorem tangent_germ_right {a : X} {V W : X → B × F}
    (h : V =ᶠ[𝓝 a] W) (R : X → B × F) :
    tangentBracket a R V = tangentBracket a R W := by
  have hd : fieldD a V = fieldD a W := (coords_germ h).fderiv_eq
  unfold tangentBracket
  rw [hd, h.eq_of_nhds]

/-- Every smooth germ in the actual vertical antiholomorphic tangent
is represented by a test U. The extension by zero off the graph locus
retains both prescribed germs and their derivatives at a. -/
theorem vertical_germ (a : X) (V W : X → B × F)
    (hv : RegularAt a V) (hw : RegularAt a W)
    (h : ∀ᶠ x in 𝓝 a, pairAt x (V x) (W x) ∈ P.T01 x) :
    ∃ U : ∀ x, Fiber P x, VRegular P a U ∧
      V =ᶠ[𝓝 a] verticalField P U ∧ W =ᶠ[𝓝 a] verticalField P (turn P U) := by
  classical
  let A (x : X) (v : Fiber P x) : Prop :=
    pairAt x (V x) (W x) = vec v.val (P.J x v).val
  let U (x : X) : Fiber P x :=
    if hx : ∃ v : Fiber P x, A x v then Classical.choose hx else 0
  have he : ∀ᶠ x in 𝓝 a, A x (U x) := by
    filter_upwards [h] with x hx
    have ex : ∃ v : Fiber P x, A x v := hx
    unfold U
    rw [dif_pos ex]
    exact Classical.choose_spec ex
  have hV : V =ᶠ[𝓝 a] verticalField P U := by
    filter_upwards [he] with x hx
    exact congrArg vr hx
  have hW : W =ᶠ[𝓝 a] verticalField P (turn P U) := by
    filter_upwards [he] with x hx
    exact congrArg vi hx
  exact ⟨U, ⟨regular_germ hV.symm hv, regular_germ hW.symm hw⟩, hV, hW⟩

/-- Bracket closure against every smooth local pair V+iW taking
values in the vertical antiholomorphic tangent near a. -/
def LiftOnGerms (a : X) (R T : X → B × F) : Prop :=
  ∀ V W : X → B × F, RegularAt a V → RegularAt a W →
    (∀ᶠ x in 𝓝 a, pairAt x (V x) (W x) ∈ P.T01 x) →
    pairAt a (tangentBracket a R V + tangentBracket a T W)
      (tangentBracket a R W - tangentBracket a T V) ∈ P.T01 a

theorem lift_on_germs_iff (a : X) (R T : X → B × F) :
    LiftOnGerms P a R T ↔ ∀ U, VRegular P a U → BracketTest P a R T U := by
  constructor
  · intro h U hu
    have he : ∀ᶠ x in 𝓝 a,
        pairAt x (verticalField P U x) (verticalField P (turn P U) x) ∈ P.T01 x :=
      Filter.Eventually.of_forall fun x => ⟨U x, rfl⟩
    exact (lift_test_iff P a R T U).mp
      (h (verticalField P U) (verticalField P (turn P U)) hu.1 hu.2 he)
  · intro h V W hv hw he
    obtain ⟨U, hu, hV, hW⟩ := vertical_germ P a V W hv hw he
    rw [tangent_germ_right hV R, tangent_germ_right hW T,
      tangent_germ_right hW R, tangent_germ_right hV T]
    exact (lift_test_iff P a R T U).mpr (h U hu)

theorem lift_on_germs_congr {a : X} {R T A D : X → B × F}
    (hr : R =ᶠ[𝓝 a] A) (ht : T =ᶠ[𝓝 a] D) :
    LiftOnGerms P a R T ↔ LiftOnGerms P a A D := by
  unfold LiftOnGerms
  simp only [tangent_germ hr, tangent_germ ht]

theorem good_congr {a : X} {r : ℝ} {L M K N : Family B F X}
    (h : GoodAt P H g a r L M) (hl : K =ᶠ[𝓝 a] L) (hm : N =ᶠ[𝓝 a] M) :
    GoodAt P H g a r K N := by
  have sl (b : B) : sample P.f K a b =ᶠ[𝓝 a] sample P.f L a b := by
    filter_upwards [hl] with x hx
    unfold sample
    rw [hx]
  have sm (b : B) : sample P.f N a b =ᶠ[𝓝 a] sample P.f M a b := by
    filter_upwards [hm] with x hx
    unfold sample
    rw [hx]
  refine ⟨fun b => regular_germ (sl b) (h.smooth b),
    fun b => regular_germ (sm b) (h.translated b), ?_, ?_, ?_⟩
  · intro b
    rw [hl.eq_of_nhds]
    exact h.bar b
  · intro b U W hu hw
    have he (V : ∀ x, Fiber P x) :
        br P H a (sample P.f K a b) V = br P H a (sample P.f L a b) V :=
      congrArg (project P H a) (tangent_germ (sl b) (verticalField P V))
    unfold lieOmega dg
    rw [(sl b).eq_of_nhds, he U, he W]
    exact h.symplectic b U W hu hw
  · intro b U hu
    simp only [BracketTest, tangent_germ (sm b), tangent_germ (sm (Complex.I • b))]
    exact h.lifting b U hu

theorem good_sum {ι : Type*} (a : X) (t : Finset ι) (r : ι → ℝ)
    (L M : ι → Family B F X)
    (h : ∀ i, GoodAt P H g a (r i) (L i) (M i)) :
    GoodAt P H g a (∑ i ∈ t, r i) (∑ i ∈ t, L i) (∑ i ∈ t, M i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact good_zero P H g a
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact good_add P H g (h i) ih

end

end ComplexFiberBundle.Geometry.Twisting.TwistedLifts.LiftConstruction
