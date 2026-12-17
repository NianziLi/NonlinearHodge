import ComplexFiberBundle.Geometry.Twisting.ProductTransport

/-!
Li–Sheng, §6.1, Proposition 6.9. We construct the real correction to
the local product operator from the two infinitesimal automorphisms
in each coefficient of the Dolbeault difference. The final comparison
uses the real holomorphic Killing equations and the usual normalized
projection of real base vectors.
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

/-- The two Lie derivative conditions for a vertical infinitesimal
automorphism of the Kähler fiber, expressed using J and ω. -/
structure InfinitesimalAt (a : X) (Z : X → B × F) : Prop where
  regular : RegularAt a Z
  vertical : baseDifferential P a (Z a) = 0
  holomorphic : ∀ U, VRegular P a U → ∃ v : Fiber P a,
    tangentBracket a Z (verticalField P U) = inc P a v ∧
    tangentBracket a Z (verticalField P (turn P U)) = inc P a (P.J a v)
  preserves : ∀ U W, VRegular P a U → VRegular P a W → lieOmega P H g a Z U W = 0

private theorem aut_zero (a : X) : InfinitesimalAt P H g a 0 := by
  refine ⟨regular_zero (B := B) (F := F) a, map_zero (baseDifferential P a), ?_, ?_⟩
  · intro U _
    refine ⟨0, ?_, ?_⟩ <;> simp only [tangent_zero, map_zero]
  · intro U W _ _
    exact lie_zero P H g a U W

private theorem aut_add {a : X} {Z V : X → B × F}
    (h : InfinitesimalAt P H g a Z) (k : InfinitesimalAt P H g a V) :
    InfinitesimalAt P H g a (Z + V) := by
  refine ⟨regular_add h.regular k.regular, ?_, ?_, ?_⟩
  · rw [Pi.add_apply, map_add, h.vertical, k.vertical, add_zero]
  · intro U hu
    obtain ⟨v, hv, hv'⟩ := h.holomorphic U hu
    obtain ⟨w, hw, hw'⟩ := k.holomorphic U hu
    refine ⟨v + w, ?_, ?_⟩
    · rw [tangent_add h.regular k.regular, hv, hw, map_add]
    · rw [tangent_add h.regular k.regular, hv', hw', map_add (P.J a), map_add]
  · intro U W hu hw
    rw [lieOmega_add P H g a Z V U W h.regular k.regular,
      h.preserves U W hu hw, k.preserves U W hu hw, add_zero]

private theorem aut_weight {a : X} {w : X → ℝ} {Z : X → B × F}
    (hw : BasicAt P a w) (h : InfinitesimalAt P H g a Z) :
    InfinitesimalAt P H g a (fun x => w x • Z x) := by
  refine ⟨regular_weight P hw h.regular, ?_, ?_, ?_⟩
  · rw [map_smul, h.vertical, smul_zero]
  · intro U hu
    obtain ⟨v, hv, hv'⟩ := h.holomorphic U hu
    refine ⟨w a • v, ?_, ?_⟩
    · rw [tangent_weight P hw h.regular, hv, map_smul]
    · rw [tangent_weight P hw h.regular, hv', map_smul (P.J a), map_smul]
  · intro U W hu hv
    rw [lie_weight P H g hw h.regular, h.preserves U W hu hv, mul_zero]

private theorem aut_sum {ι : Type*} (a : X) (t : Finset ι) (Z : ι → X → B × F)
    (h : ∀ i, InfinitesimalAt P H g a (Z i)) :
    InfinitesimalAt P H g a (∑ i ∈ t, Z i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact aut_zero P H g a
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact aut_add P H g (h i) ih

private theorem two_aut_test {a : X} {Z V : X → B × F}
    (h : InfinitesimalAt P H g a Z) (k : InfinitesimalAt P H g a V)
    (U : ∀ x, Fiber P x) (hu : VRegular P a U) : BracketTest P a Z V U := by
  obtain ⟨v, hv, hv'⟩ := h.holomorphic U hu
  obtain ⟨w, hw, hw'⟩ := k.holomorphic U hu
  refine ⟨v + P.J a w, ?_, ?_⟩
  · rw [hv, hw', map_add]
  · rw [hv', hw, map_add (P.J a), P.square, map_add (inc P a),
      map_neg, sub_eq_add_neg]

/-- Holomorphic base coordinates and their differential in preferred
tangent frames. The germ identity fixes the coordinate covectors
throughout a neighborhood of each center. -/
structure CoordinateFrame (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    {S : Type w} [TopologicalSpace S] [ChartedSpace B S] (O : Set S) where
  n : ℕ
  chart : OpenPartialHomeomorph S (Fin n → ℂ)
  domain : O ⊆ chart.source
  holomorphic : ContMDiffOn 𝓘(ℂ, B) 𝓘(ℂ, Fin n → ℂ) 1 chart chart.source
  holomorphic_inv : ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, B) 1 chart.symm chart.target
  smooth : ∀ s ∈ O, ∀ i,
    ContDiffAt ℝ ∞ (fun q => chart (back B s q) i) (center B s)
  covector : Fin n → S → B →ₗ[ℂ] ℂ
  differential : ∀ s ∈ O, ∀ b i,
    (fun q => covector i (back B s q) (baseFrame (B := B) s (back B s q) b))
      =ᶠ[𝓝 (center B s)]
    fun q => fderiv ℝ (fun r => chart (back B s r) i) q b

def coordinateD {O : Set S} (C : CoordinateFrame B O)
    (i : Fin C.n) (s : S) (b : B) : ℂ :=
  fderiv ℝ (fun r => C.chart (back B s r) i) (center B s) b

theorem covector_value {O : Set S} (C : CoordinateFrame B O)
    (s : S) (hs : s ∈ O) (b : B) (i : Fin C.n) :
    C.covector i s b = coordinateD C i s b := by
  have h := (C.differential s hs b i).eq_of_nhds
  change C.covector i (back B s (center B s))
    (baseFrame (B := B) s (back B s (center B s)) b) = coordinateD C i s b at h
  rw [back_center, frame_value_at_center] at h
  exact h

private theorem coordinate_regular {O : Set S} (C : CoordinateFrame B O)
    (s : S) (hs : s ∈ O) (b : B) (i : Fin C.n) (l : ℂ →L[ℝ] ℝ) :
    BaseRegular B s (fun t => l (C.covector i t (baseFrame (B := B) s t b))) := by
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ (fun q => C.chart (back B s q) i))
      (center B s) := (C.smooth s hs i).fderiv_right (by simp)
  have hv : ContDiffAt ℝ ∞
      (fun q => fderiv ℝ (fun r => C.chart (back B s r) i) q b) (center B s) :=
    hD.clm_apply contDiffAt_const
  unfold BaseRegular
  apply (l.contDiff.contDiffAt.comp (center B s) hv).congr_of_eventuallyEq
  filter_upwards [C.differential s hs b i] with q hq
  exact congrArg l hq

/-- The internal coefficient convention uses the unhalved base vector
b+iIb of DolbeaultGraphTranslation. -/
structure CoefficientWriting (O : Set S) (R : Family B F X) where
  coords : CoordinateFrame B O
  realPart : Fin coords.n → X → B × F
  imagPart : Fin coords.n → X → B × F
  real_aut : ∀ i a, P.f a ∈ O → InfinitesimalAt P H g a (realPart i)
  imag_aut : ∀ i a, P.f a ∈ O → InfinitesimalAt P H g a (imagPart i)
  expansion : ∀ x, P.f x ∈ O → ∀ b,
    barClass P x (R x b) (R x (Complex.I • b)) +
      barClass P x
        (∑ i, ((coordinateD coords i (P.f x) b).re • realPart i x +
          (coordinateD coords i (P.f x) b).im • imagPart i x))
        (∑ i, ((coordinateD coords i (P.f x) b).re • imagPart i x -
          (coordinateD coords i (P.f x) b).im • realPart i x)) = H.op x b

variable {O : Set S} {R : Family B F X}

/-- The correction needs no choice of a conjugation on an automorphism
algebra and no uniqueness of the coefficient decomposition. -/
def correction {H : Dolbeault P} {g : VerticalMetric P}
    (W : CoefficientWriting P H g O R) : Family B F X := fun x =>
  ∑ i, ((Complex.reCLM.toLinearMap.comp
      ((W.coords.covector i (P.f x)).restrictScalars ℝ)).smulRight (W.realPart i x) +
    (Complex.imCLM.toLinearMap.comp
      ((W.coords.covector i (P.f x)).restrictScalars ℝ)).smulRight (W.imagPart i x))

private theorem correction_apply (W : CoefficientWriting P H g O R) (x : X) (b : B) :
    correction P W x b = ∑ i,
      ((W.coords.covector i (P.f x) b).re • W.realPart i x +
        (W.coords.covector i (P.f x) b).im • W.imagPart i x) := by
  unfold correction
  rw [LinearMap.sum_apply] <;> rfl

private theorem correction_rotate (W : CoefficientWriting P H g O R) (x : X) (b : B) :
    correction P W x (Complex.I • b) = ∑ i,
      ((W.coords.covector i (P.f x) b).re • W.imagPart i x -
        (W.coords.covector i (P.f x) b).im • W.realPart i x) := by
  rw [correction_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul (W.coords.covector i (P.f x)), smul_eq_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, mul_zero, mul_one, zero_sub, zero_add, add_zero, neg_smul] <;> abel

private theorem correction_bar (W : CoefficientWriting P H g O R)
    (a : X) (ha : P.f a ∈ O) (b : B) :
    barClass P a ((R + correction P W) a b)
      ((R + correction P W) a (Complex.I • b)) = H.op a b := by
  change barClass P a (R a b + correction P W a b)
    (R a (Complex.I • b) + correction P W a (Complex.I • b)) = _
  rw [class_add, correction_apply P H g W a b, correction_rotate P H g W a b]
  simp only [covector_value W.coords (P.f a) ha b]
  exact W.expansion a ha b

private theorem correction_aut (W : CoefficientWriting P H g O R)
    (a : X) (ha : P.f a ∈ O) (b : B) :
    InfinitesimalAt P H g a (sample P.f (correction P W) a b) := by
  let z (i : Fin W.coords.n) (s : S) :=
    W.coords.covector i s (baseFrame (B := B) (P.f a) s b)
  let Z (i : Fin W.coords.n) : X → B × F :=
    (fun x => (z i (P.f x)).re • W.realPart i x) +
      (fun x => (z i (P.f x)).im • W.imagPart i x)
  have he : sample P.f (correction P W) a b = ∑ i, Z i := by
    funext x
    rw [Finset.sum_apply]
    unfold sample
    rw [correction_apply] <;> rfl
  rw [he]
  apply aut_sum P H g a Finset.univ Z
  intro i
  have hr : BasicAt P a (fun x => (z i (P.f x)).re) :=
    basic_pullback P (a := a) (coordinate_regular W.coords _ ha b i Complex.reCLM)
  have hi : BasicAt P a (fun x => (z i (P.f x)).im) :=
    basic_pullback P (a := a) (coordinate_regular W.coords _ ha b i Complex.imCLM)
  exact aut_add P H g (aut_weight P H g hr (W.real_aut i a ha))
    (aut_weight P H g hi (W.imag_aut i a ha))

/-- The corrected product induces the prescribed Dolbeault class,
preserves the fundamental form, and passes the translated lifting test. -/
theorem corrected_product
    (hsym : ∀ a (v w : Fiber P a), g a v w = g a w v)
    (hJ : ∀ a (v w : Fiber P a), g a (P.J a v) w = -g a v (P.J a w))
    {Ω : Y → ModelForm F}
    (hΩ : ∀ y, ContDiffAt ℝ ∞ (modelCoefficients Ω y) (center F y))
    (C : SymplecticProduct P g Ω O)
    (W : CoefficientWriting P H g O C.horizontal)
    (theta : Forms P) (htheta : FamilySmooth P.f (displacement P theta))
    (hlift : ∀ a, P.f a ∈ O → ∀ b,
      LiftOnGerms P a
        (sample P.f (C.horizontal + displacement P theta) a b)
        (sample P.f (C.horizontal + displacement P theta) a (Complex.I • b)))
    (a : X) (ha : P.f a ∈ O) :
    GoodAt P H g a 1 (C.horizontal + correction P W)
      (C.horizontal + correction P W + displacement P theta) := by
  let D := displacement P theta
  let K := correction P W
  have hr := product_regular P g C a ha
  have hk := correction_aut P H g W a ha
  have ht (b : B) : RegularAt a (sample P.f (C.horizontal + D) a b) :=
    regular_add (hr b) (htheta a b)
  have hs (b : B) : RegularAt a (sample P.f (C.horizontal + K) a b) :=
    regular_add (hr b) (hk b).regular
  refine ⟨hs, fun b => regular_add (hs b) (htheta a b), ?_, ?_, ?_⟩
  · intro b
    rw [one_smul]
    exact correction_bar P H g W a ha b
  · intro b U V hu hv
    rw [sample_add, lieOmega_add P H g a _ _ U V (hr b) (hk b).regular,
      product_preserves P H g hsym hJ hΩ C a ha b U V hu hv,
      (hk b).preserves U V hu hv, add_zero]
  · intro b U hu
    have h := (lift_on_germs_iff P a _ _).mp (hlift a ha b) U hu
    have k := two_aut_test P H g (hk b) (hk (Complex.I • b)) U hu
    have he : C.horizontal + correction P W + displacement P theta =
        (C.horizontal + displacement P theta) + correction P W := by abel
    rw [he]
    exact test_add P (ht b) (ht (Complex.I • b))
      (hk b).regular (hk (Complex.I • b)).regular h k

/-- The real equations L_Z J = 0 and L_Z g = 0, using the actual
Lie brackets in the total space. The field is vertical, so these
are the infinitesimal holomorphic isometry equations on each fiber.
No Dolbeault splitting occurs in this definition. -/
structure HolomorphicKillingAt (a : X) (Z : X → B × F) : Prop where
  regular : RegularAt a Z
  vertical : baseDifferential P a (Z a) = 0
  holomorphic : ∀ (U : ∀ x, Fiber P x), VRegular P a U → ∀ v : Fiber P a,
    tangentBracket a Z (verticalField P U) = inc P a v →
    tangentBracket a Z (verticalField P (turn P U)) = inc P a (P.J a v)
  killing : ∀ (U W : ∀ x, Fiber P x), VRegular P a U → VRegular P a W →
    ∀ v w : Fiber P a,
    tangentBracket a Z (verticalField P U) = inc P a v →
    tangentBracket a Z (verticalField P W) = inc P a w →
    fderiv ℝ (metricEntry P g a U W) (center (B × F) a) (Z a) =
      g a v (W a) + g a (U a) w

private theorem rotate_regular (a : X) (U : ∀ x, Fiber P x)
    (hu : VRegular P a U) : VRegular P a (turn P U) := by
  refine ⟨hu.2, ?_⟩
  have hn : fieldCoords a (verticalField P (turn P (turn P U))) =
      -fieldCoords a (verticalField P U) := by
    funext q
    let y := back (B × F) a q
    change chartTransport a q (inc P y (P.J y (P.J y (U y)))) =
      -(chartTransport a q (inc P y (U y)))
    rw [P.square, map_neg (inc P y), map_neg (chartTransport a q)]
  unfold RegularAt
  rw [hn]
  have h : ContDiffAt ℝ ∞ (fieldCoords a (verticalField P U))
      (center (B × F) a) := hu.1
  exact h.neg

/-- On a vertical germ the holomorphic Killing equations are equivalent
to the two symmetry equations used by the local construction. The
reverse implication uses verticality of brackets, proved from Df.
The forward implication substitutes J³U for U in the ω equation. -/
theorem infinitesimal_iff_holomorphicKilling
    (hsym : ∀ a (v w : Fiber P a), g a v w = g a w v)
    (hJ : ∀ a (v w : Fiber P a), g a (P.J a v) w = -g a v (P.J a w))
    (a : X) (Z : X → B × F)
    (hz : ∀ᶠ x in 𝓝 a, baseDifferential P x (Z x) = 0) :
    InfinitesimalAt P H g a Z ↔ HolomorphicKillingAt P g a Z := by
  have recover (U : ∀ x, Fiber P x) (v : Fiber P a)
      (e : tangentBracket a Z (verticalField P U) = inc P a v) :
      br P H a Z U = v :=
    (congrArg (project P H a) e).trans (project_inc P H a v)
  have eqPres (U W : ∀ x, Fiber P x) (v w : Fiber P a)
      (ev : tangentBracket a Z (verticalField P U) = inc P a v)
      (ew : tangentBracket a Z (verticalField P W) = inc P a w) :
      lieOmega P H g a Z U W = 0 ↔
      fderiv ℝ (metricEntry P g a (turn P U) W) (center (B × F) a) (Z a) =
        g a (P.J a v) (W a) + g a (turn P U a) w := by
    rw [lie_formula P H g hsym hJ, recover U v ev, recover W w ew,
      sub_eq_zero, sub_eq_iff_eq_add,
      add_comm (omegaValue P g a (U a) w) (omegaValue P g a v (W a))] <;> rfl
  constructor
  · intro h
    refine ⟨h.regular, h.vertical, ?_, ?_⟩
    · intro U hu v hv
      obtain ⟨u, eu, eju⟩ := h.holomorphic U hu
      have e : u = v := (recover U u eu).symm.trans (recover U v hv)
      rw [← e]
      exact eju
    · intro U W hu hw u w eu ew
      let A := turn P (turn P (turn P U))
      have hA : VRegular P a A :=
        rotate_regular P a _ (rotate_regular P a _ (rotate_regular P a U hu))
      have ht : turn P A = U := by
        funext x
        change P.J x (P.J x (P.J x (P.J x (U x)))) = U x
        rw [P.square, P.square, neg_neg]
      obtain ⟨v, ev, ejv⟩ := h.holomorphic A hA
      rw [ht] at ejv
      have e : P.J a v = u :=
        (recover U (P.J a v) ejv).symm.trans (recover U u eu)
      have k := (eqPres A W v w ev ew).mp (h.preserves A W hA hw)
      rw [ht, e] at k
      exact k
  · intro h
    have hb (U : ∀ x, Fiber P x) (hu : VRegular P a U) :
        tangentBracket a Z (verticalField P U) = inc P a (br P H a Z U) :=
      (bracket_of_vertical_germ P H a Z h.regular hz U hu).symm
    refine ⟨h.regular, h.vertical, ?_, ?_⟩
    · intro U hu
      exact ⟨br P H a Z U, hb U hu, h.holomorphic U hu _ (hb U hu)⟩
    · intro U W hu hw
      apply (eqPres U W _ _ (hb U hu) (hb W hw)).mpr
      exact h.killing (turn P U) W (rotate_regular P a U hu) hw
        (P.J a (br P H a Z U)) (br P H a Z W)
        (h.holomorphic U hu _ (hb U hu)) (hb W hw)

/-- The paper's coefficient condition on the usual projection
(b+iIb)/2. For dz_j(b)=p+iq the coefficient u_j+i v_j contributes
the quotient class of the pair (pu_j+qv_j,pv_j-qu_j).
The two real fields satisfy the holomorphic Killing equations separately. -/
structure NormalizedCoefficients (O : Set S) (R : Family B F X) where
  coords : CoordinateFrame B O
  realField : Fin coords.n → X → B × F
  imagField : Fin coords.n → X → B × F
  real_aut : ∀ i a, P.f a ∈ O → HolomorphicKillingAt P g a (realField i)
  imag_aut : ∀ i a, P.f a ∈ O → HolomorphicKillingAt P g a (imagField i)
  expansion : ∀ x, P.f x ∈ O → ∀ b : B,
    barClass P x (R x ((2 : ℝ)⁻¹ • b))
      (R x (Complex.I • ((2 : ℝ)⁻¹ • b))) +
      barClass P x
        (∑ i, ((coordinateD coords i (P.f x) b).re • realField i x +
          (coordinateD coords i (P.f x) b).im • imagField i x))
        (∑ i, ((coordinateD coords i (P.f x) b).re • imagField i x -
          (coordinateD coords i (P.f x) b).im • realField i x)) =
      H.op x ((2 : ℝ)⁻¹ • b)

theorem half_sum_self (b : B) : (2 : ℝ)⁻¹ • (b + b) = b := by
  rw [← two_smul ℝ b, smul_smul,
    inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]

private theorem aut_on_open
    (hsym : ∀ a (v w : Fiber P a), g a v w = g a w v)
    (hJ : ∀ a (v w : Fiber P a), g a (P.J a v) w = -g a v (P.J a w))
    (ho : IsOpen O) {Z : X → B × F}
    (h : ∀ a, P.f a ∈ O → HolomorphicKillingAt P g a Z)
    (a : X) (ha : P.f a ∈ O) : InfinitesimalAt P H g a Z := by
  have hn : ∀ᶠ x in 𝓝 a, P.f x ∈ O :=
    (P.smooth a).continuousAt.tendsto (ho.mem_nhds ha)
  exact (infinitesimal_iff_holomorphicKilling P H g hsym hJ a Z
    (hn.mono fun x hx => (h x hx).vertical)).mpr (h a ha)

/-- Evaluation on the unhalved graph vector doubles both real fields.
This follows by applying the normalized coefficient equality to b+b.
The correction therefore uses exactly the supplied coefficient data. -/
def writingOfNormalized
    (hsym : ∀ a (v w : Fiber P a), g a v w = g a w v)
    (hJ : ∀ a (v w : Fiber P a), g a (P.J a v) w = -g a v (P.J a w))
    (ho : IsOpen O) (A : NormalizedCoefficients P H g O R) :
    CoefficientWriting P H g O R where
  coords := A.coords
  realPart := fun i => A.realField i + A.realField i
  imagPart := fun i => A.imagField i + A.imagField i
  real_aut := by
    intro i a ha
    have h := aut_on_open P H g hsym hJ ho (A.real_aut i) a ha
    exact aut_add P H g h h
  imag_aut := by
    intro i a ha
    have h := aut_on_open P H g hsym hJ ho (A.imag_aut i) a ha
    exact aut_add P H g h h
  expansion := by
    intro x hx b
    have h := A.expansion x hx (b + b)
    rw [half_sum_self b] at h
    have hd (i : Fin A.coords.n) :
        coordinateD A.coords i (P.f x) (b + b) =
          coordinateD A.coords i (P.f x) b + coordinateD A.coords i (P.f x) b := by
      unfold coordinateD
      rw [map_add]
    simpa only [hd, Complex.add_re, Complex.add_im, add_smul,
      Pi.add_apply, smul_add] using h

end

end ComplexFiberBundle.Geometry.Twisting.TwistedLifts.LiftConstruction
