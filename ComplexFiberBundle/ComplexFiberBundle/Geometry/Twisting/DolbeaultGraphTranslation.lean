import ComplexFiberBundle.Geometry.ComplexBundles.ComplexFiberBundle
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel

namespace ComplexFiberBundle.Geometry.Twisting.TwistedLifts

noncomputable section

open scoped Manifold ContDiff
open TopologicalSpace
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv:2602.13838v3, Lemma 6.8 and the argument of
Lemma 4.9. We work on the smooth bundle of Definition 2.1. The two
vertical eigenspaces and the complexification convention are those
of ComplexFiberBundleOver. Taking the real coordinate of a vertical
(1,0) vector gives its real displacement in this convention. -/

universe u v w z

section Frames

variable {B F : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X : Type v} [TopologicalSpace X] [ChartedSpace (B × F) X]

def chartTransport (a : X) (q : B × F) : (B × F) →ₗ[ℝ] (B × F) :=
  chartD B F a ((chartAt (B × F) a).symm q)

def fieldCoords (a : X) (R : X → B × F) (q : B × F) : B × F :=
  chartTransport a q (R ((chartAt (B × F) a).symm q))

def RegularAt (a : X) (R : X → B × F) : Prop :=
  ContDiffAt ℝ ∞ (fieldCoords a R) ((chartAt (B × F) a) a)

def fieldD (a : X) (R : X → B × F) : (B × F) →L[ℝ] (B × F) :=
  fderiv ℝ (fieldCoords a R) ((chartAt (B × F) a) a)

private theorem coords_add (a : X) (R T : X → B × F) :
    fieldCoords a (R + T) = fieldCoords a R + fieldCoords a T := by
  funext q
  exact map_add (chartTransport a q) (R ((chartAt (B × F) a).symm q))
    (T ((chartAt (B × F) a).symm q))

private theorem coords_sub (a : X) (R T : X → B × F) :
    fieldCoords a (R - T) = fieldCoords a R - fieldCoords a T := by
  funext q
  exact map_sub (chartTransport a q) (R ((chartAt (B × F) a).symm q))
    (T ((chartAt (B × F) a).symm q))

theorem regular_zero (a : X) : RegularAt a (0 : X → B × F) := by
  have h : fieldCoords a (0 : X → B × F) = fun _ => (0 : B × F) := by
    funext q
    exact map_zero (chartTransport a q)
  unfold RegularAt
  rw [h]
  exact contDiffAt_const

private theorem regular_add {a : X} {R T : X → B × F}
    (p : RegularAt a R) (q : RegularAt a T) : RegularAt a (R + T) := by
  unfold RegularAt at p q ⊢
  rw [coords_add]
  exact p.add q

private theorem regular_sub {a : X} {R T : X → B × F}
    (p : RegularAt a R) (q : RegularAt a T) : RegularAt a (R - T) := by
  unfold RegularAt at p q ⊢
  rw [coords_sub]
  exact p.sub q

theorem regular_neg {a : X} {R : X → B × F}
    (p : RegularAt a R) : RegularAt a (-R) := by
  have h := regular_sub (regular_zero (B := B) (F := F) a) p
  rw [zero_sub] at h
  exact h

theorem fieldD_add {a : X} {R T : X → B × F}
    (p : RegularAt a R) (q : RegularAt a T) :
    fieldD a (R + T) = fieldD a R + fieldD a T := by
  unfold RegularAt at p q
  unfold fieldD
  rw [coords_add]
  exact ((p.differentiableAt (by simp)).hasFDerivAt.add
    (q.differentiableAt (by simp)).hasFDerivAt).fderiv

variable [NormedSpace ℂ B] {S : Type w} [TopologicalSpace S] [ChartedSpace B S]

/-- A coordinate vector in the holomorphic base chart, transported back
by the differential of the inverse chart. -/
def baseFrame (s t : S) : B →ₗ[ℂ] B :=
  (mfderiv 𝓘(ℂ, B) 𝓘(ℂ, B) (fun q : B => (chartAt B s).symm q)
    ((chartAt B s) t)).toLinearMap

def sample (f : X → S) (L : X → B →ₗ[ℝ] (B × F)) (a : X) (b : B) : X → B × F :=
  fun y => L y (baseFrame (B := B) (f a) (f y) b)

theorem sample_add (f : X → S) (L M : X → B →ₗ[ℝ] (B × F))
    (a : X) (b : B) :
    sample f (L + M) a b = sample f L a b + sample f M a b := rfl

/-- Smoothness of the coefficients in the tangent and pullback tangent
frames. The base is finite dimensional in the application. -/
def FamilySmooth (f : X → S) (L : X → B →ₗ[ℝ] (B × F)) : Prop :=
  ∀ (a : X) (b : B), RegularAt a (sample f L a b)

variable {f : X → S}

theorem family_add {L M : X → B →ₗ[ℝ] (B × F)}
    (hL : FamilySmooth f L) (hM : FamilySmooth f M) :
    FamilySmooth f (L + M) := by
  intro a b
  exact regular_add (hL a b) (hM a b)

theorem family_sub {L M : X → B →ₗ[ℝ] (B × F)}
    (hL : FamilySmooth f L) (hM : FamilySmooth f M) :
    FamilySmooth f (L - M) := by
  intro a b
  exact regular_sub (hL a b) (hM a b)

end Frames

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
  (P : ComplexFiberBundleOver B F X S Y)

abbrev Fiber (x : X) := ↥(verticalSpace B F P.f x)

/-- The raw relative tangent-valued base (1,0)-forms. -/
abbrev Forms := (x : X) → B →ₗ[ℂ] ↥(P.T10 x)

/-- The real differential in the manifold library's model spaces. -/
def baseDifferential (x : X) : (B × F) →ₗ[ℝ] B :=
  bundleD (B := B) (V := F) P.f x

def inc (x : X) : Fiber P x →ₗ[ℝ] (B × F) :=
  (verticalSpace B F P.f x).subtype

private def graph (x : X) (a : Fiber P x) : ↥(P.T10 x) := by
  refine ⟨vec a.val ((-(P.J x)) a).val, ?_⟩
  change ∃ k : Fiber P x,
    vec a.val ((-(P.J x)) a).val = vec k.val ((-(P.J x)) k).val
  exact ⟨a, rfl⟩

private theorem graph_exists (x : X) (q : ↥(P.T10 x)) :
    ∃ a : Fiber P x, q = graph P x a := by
  have h : ∃ k : Fiber P x, q.val = vec k.val ((-(P.J x)) k).val := q.property
  obtain ⟨a, ha⟩ := h
  exact ⟨a, Subtype.ext ha⟩

/-- The inverse of the vertical (1,0) graph map. -/
def realPart (x : X) : ↥(P.T10 x) →+ Fiber P x where
  toFun q := ⟨vr q.val, by
    obtain ⟨a, rfl⟩ := graph_exists P x q
    exact a.property⟩
  map_zero' := by
    apply Subtype.ext
    rfl
  map_add' q t := by
    apply Subtype.ext
    rfl

private theorem graph_realPart (x : X) (q : ↥(P.T10 x)) :
    graph P x (realPart P x q) = q := by
  obtain ⟨a, rfl⟩ := graph_exists P x q
  rfl

private theorem realPart_injective (x : X) : Function.Injective (realPart P x) := by
  intro q t h
  exact (graph_realPart P x q).symm.trans
    ((congrArg (graph P x) h).trans (graph_realPart P x t))

theorem realPart_I (x : X) (q : ↥(P.T10 x)) :
    realPart P x (Complex.I • q) = P.J x (realPart P x q) := by
  obtain ⟨a, rfl⟩ := graph_exists P x q
  apply Subtype.ext
  change vr (Complex.I • vec a.val ((-(P.J x)) a).val) = (P.J x a).val
  rw [(vecCoordinateLaws a.val ((-(P.J x)) a).val).2.2]
  exact neg_neg (P.J x a).val

private theorem realPart_real (x : X) (r : ℝ) (q : ↥(P.T10 x)) :
    realPart P x ((r : ℂ) • q) = r • realPart P x q := by
  apply Subtype.ext
  change vr ((r : ℂ) • q.val) = r • vr q.val
  rw [vr_smul]
  simp <;> rfl

private theorem realPart_scalar (x : X) (c : ℂ) (q : ↥(P.T10 x)) :
    realPart P x (c • q) =
      c.re • realPart P x q + c.im • P.J x (realPart P x q) := by
  calc
    _ = realPart P x (((c.re : ℂ) + (c.im : ℂ) * Complex.I) • q) := by
      rw [Complex.re_add_im]
    _ = _ := by
      rw [add_smul, mul_smul, map_add, realPart_real, realPart_real, realPart_I]

private theorem real_action (r : ℝ) (b : B) : (r : ℂ) • b = r • b := by
  have e : (r : ℂ) = r • (1 : ℂ) := by
    rw [Algebra.smul_def, mul_one] <;> rfl
  rw [e, smul_assoc, one_smul]

theorem scalar_parts (c : ℂ) (b : B) :
    c • b = c.re • b + c.im • (Complex.I • b) := by
  calc
    c • b = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • b := by
      rw [Complex.re_add_im]
    _ = _ := by rw [add_smul, mul_smul, real_action, real_action]

private def asReal (x : X) (d : B →ₗ[ℂ] ↥(P.T10 x)) :
    B →ₗ[ℝ] Fiber P x where
  toFun b := realPart P x (d b)
  map_add' b c := by rw [map_add d, map_add]
  map_smul' r b := by
    change realPart P x (d (r • b)) = r • realPart P x (d b)
    rw [← real_action r b, map_smul d, realPart_real]

private def asComplex (x : X) (A : B →ₗ[ℝ] Fiber P x)
    (h : ∀ b, A (Complex.I • b) = P.J x (A b)) : B →ₗ[ℂ] ↥(P.T10 x) where
  toFun b := graph P x (A b)
  map_add' b c := by
    apply realPart_injective P x
    rw [map_add (realPart P x)]
    exact A.map_add b c
  map_smul' c b := by
    change graph P x (A (c • b)) = c • graph P x (A b)
    apply realPart_injective P x
    rw [realPart_scalar]
    change A (c • b) = c.re • A b + c.im • P.J x (A b)
    rw [scalar_parts c b, map_add, map_smul A c.re, map_smul A c.im, h b]

/-- Real displacement of a splitting by a vertical complex-linear form. -/
def displacement : Forms P →+ (X → B →ₗ[ℝ] (B × F)) where
  toFun d x := (inc P x).comp (asReal P x (d x))
  map_zero' := by
    funext x
    apply LinearMap.ext
    intro b
    change inc P x (realPart P x 0) = 0
    rw [map_zero, map_zero]
  map_add' d e := by
    funext x
    apply LinearMap.ext
    intro b
    change inc P x (realPart P x (d x b + e x b)) =
      inc P x (realPart P x (d x b)) + inc P x (realPart P x (e x b))
    rw [map_add (realPart P x), map_add (inc P x)]

theorem displacement_apply (d : Forms P) (x : X) (b : B) :
    displacement P d x b = inc P x (realPart P x (d x b)) := rfl

def pairAt (x : X) (p q : B × F) : ComplexTangent B F x := vec p q

/-- The complexified (1,0) component of the real splitting L. -/
def lift10 (L : X → B →ₗ[ℝ] (B × F)) (x : X) (b : B) : ComplexTangent B F x :=
  pairAt x (L x b) (-(L x (Complex.I • b)))

theorem lift10_displacement (d : Forms P) (x : X) (b : B) :
    lift10 (displacement P d) x b = (d x b).val := by
  unfold lift10
  rw [displacement_apply P d x b, displacement_apply P d x (Complex.I • b),
    map_smul (d x), realPart_I]
  exact congrArg (fun q : ↥(P.T10 x) => q.val) (graph_realPart P x (d x b))

/-- Adding the real displacement adds exactly d to the complex lift. -/
theorem lift10_translate (L : X → B →ₗ[ℝ] (B × F)) (d : Forms P) (x : X) (b : B) :
    lift10 (L + displacement P d) x b = lift10 L x b + (d x b).val := by
  rw [← lift10_displacement P d x b]
  apply vec_ext
  · rfl
  · change -(L x (Complex.I • b) + displacement P d x (Complex.I • b)) =
      -(L x (Complex.I • b)) + -(displacement P d x (Complex.I • b))
    abel

theorem displacement_injective : Function.Injective (displacement P) := by
  intro d e h
  funext x
  apply LinearMap.ext
  intro b
  apply Subtype.ext
  exact (lift10_displacement P d x b).symm.trans
    ((congrArg (fun L : X → B →ₗ[ℝ] (B × F) => lift10 L x b) h).trans
      (lift10_displacement P e x b))

def turn (U : ∀ x, Fiber P x) (x : X) : Fiber P x := P.J x (U x)

theorem turn_turn (U : ∀ x, Fiber P x) : turn P (turn P U) = -U := by
  funext x
  exact P.square x (U x)

def verticalField (U : ∀ x, Fiber P x) (x : X) : B × F := inc P x (U x)

def column (d : Forms P) (a : X) (b : B) (y : X) : Fiber P y :=
  realPart P y (d y (baseFrame (B := B) (P.f a) (P.f y) b))

theorem sample_displacement (d : Forms P) (a : X) (b : B) :
    sample P.f (displacement P d) a b = verticalField P (column P d a b) := rfl

theorem column_I (d : Forms P) (a : X) (b : B) :
    column P d a (Complex.I • b) = turn P (column P d a b) := by
  funext y
  unfold column turn
  rw [map_smul (baseFrame (B := B) (P.f a) (P.f y)), map_smul (d y), realPart_I]

theorem column_smul (c : ℂ) (d : Forms P) (a : X) (b : B) :
    column P (c • d) a b = column P d a (c • b) := by
  funext y
  change realPart P y (c • d y (baseFrame (B := B) (P.f a) (P.f y) b)) =
    realPart P y (d y (baseFrame (B := B) (P.f a) (P.f y) (c • b)))
  rw [map_smul (baseFrame (B := B) (P.f a) (P.f y)), map_smul (d y)]

/-- The quotient by the actual vertical antiholomorphic tangent. -/
def barClass (x : X) (p q : B × F) : ComplexTangent B F x ⧸ P.T01 x :=
  Submodule.Quotient.mk (pairAt x p q)

theorem barClass_zero (x : X) : barClass P x 0 0 = 0 := by
  have h : pairAt x (0 : B × F) 0 = (0 : ComplexTangent B F x) := by
    apply vec_ext <;> rfl
  unfold barClass
  rw [h] <;> rfl

theorem barClass_eq (x : X) (p q r t : B × F) :
    barClass P x p q = barClass P x r t ↔
      ∃ a : Fiber P x, p - r = inc P x a ∧ q - t = inc P x (P.J x a) := by
  unfold barClass
  rw [Submodule.Quotient.eq]
  change (∃ a : Fiber P x,
    pairAt x p q - pairAt x r t = vec a.val (P.J x a).val) ↔ _
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, congrArg vr ha, congrArg vi ha⟩
  · rintro ⟨a, hp, hq⟩
    refine ⟨a, ?_⟩
    apply vec_ext
    · exact hp
    · exact hq

abbrev BarMaps := (x : X) → B →+ (ComplexTangent B F x ⧸ P.T01 x)

def LocalRepresentatives (d : BarMaps P) : Prop :=
  ∀ a : X, ∃ (R T : X → B →ₗ[ℝ] (B × F)) (O : Set X),
    IsOpen O ∧ a ∈ O ∧ ∀ y ∈ O, ∀ b : B,
      barClass P y (R y b) (T y b) = d y b ∧
      RegularAt y (sample P.f R y b) ∧ RegularAt y (sample P.f T y b)

/-- A smooth Dolbeault splitting of the quotient tangent sequence.
The argument b parametrizes the base vector (b,i b) of type (0,1). -/
structure Dolbeault where
  op : BarMaps P
  projects : ∀ (x : X) (b : B) (p q : B × F),
    barClass P x p q = op x b →
      baseDifferential P x p = b ∧ baseDifferential P x q = Complex.I • b
  antiLinear : ∀ (x : X) (c : ℂ) (b : B), op x (c • b) = star c • op x b
  smooth : LocalRepresentatives P op

variable (H : Dolbeault P)

private def frame (x : X) : B →ₗ[ℝ] (B × F) := Classical.choose (H.smooth x) x

private theorem frame_spec (x : X) (b : B) :
    baseDifferential P x (frame P H x b) = b := by
  obtain ⟨T, O, _, hx, hr⟩ := Classical.choose_spec (H.smooth x)
  exact (H.projects x b _ _ (hr x hx b).1).1

/-- A pointwise retraction. Its derivative is never taken. -/
def project (x : X) : (B × F) →ₗ[ℝ] Fiber P x :=
  ((LinearMap.id : (B × F) →ₗ[ℝ] (B × F)) -
    (frame P H x).comp (baseDifferential P x)).codRestrict
    (LinearMap.ker (baseDifferential P x)) (by
      intro u
      change baseDifferential P x (u - frame P H x (baseDifferential P x u)) = 0
      rw [map_sub, frame_spec, sub_self])

theorem project_inc (x : X) (a : Fiber P x) :
    project P H x (inc P x a) = a := by
  have ha : baseDifferential P x (inc P x a) = 0 := a.property
  apply Subtype.ext
  change inc P x a - frame P H x (baseDifferential P x (inc P x a)) = inc P x a
  rw [ha, map_zero, sub_zero]

def FixedBar (L : X → B →ₗ[ℝ] (B × F)) : Prop :=
  ∀ (x : X) (b : B), barClass P x (L x b) (L x (Complex.I • b)) = H.op x b

theorem fixedBar_right (L : X → B →ₗ[ℝ] (B × F)) (h : FixedBar P H L) :
    ∀ x b, baseDifferential P x (L x b) = b := by
  intro x b
  exact (H.projects x b _ _ (h x b)).1

/-- Equality of the prescribed Dolbeault components is precisely
translation by a vertical complex-linear form. -/
theorem fixedBar_iff (R : X → B →ₗ[ℝ] (B × F)) (hR : FixedBar P H R)
    (L : X → B →ₗ[ℝ] (B × F)) :
    FixedBar P H L ↔ ∃ d : Forms P, L = R + displacement P d := by
  constructor
  · intro hL
    let k (x : X) : B →ₗ[ℝ] Fiber P x := (project P H x).comp (L x - R x)
    have hk (x : X) (b : B) :
        L x b - R x b = inc P x (k x b) ∧
        k x (Complex.I • b) = P.J x (k x b) := by
      obtain ⟨a, ha, hi⟩ := (barClass_eq P x (L x b) (L x (Complex.I • b))
        (R x b) (R x (Complex.I • b))).mp ((hL x b).trans (hR x b).symm)
      change L x b - R x b = inc P x (project P H x (L x b - R x b)) ∧
        project P H x (L x (Complex.I • b) - R x (Complex.I • b)) =
          P.J x (project P H x (L x b - R x b))
      rw [ha, hi, project_inc P H x a, project_inc P H x (P.J x a)]
      exact ⟨rfl, rfl⟩
    refine ⟨fun x => asComplex P x (k x) (fun b => (hk x b).2), ?_⟩
    funext x
    apply LinearMap.ext
    intro b
    change L x b = R x b + inc P x (k x b)
    rw [← (hk x b).1]
    abel
  · rintro ⟨d, rfl⟩ x b
    rw [← hR x b, barClass_eq]
    refine ⟨realPart P x (d x b), ?_, ?_⟩
    · change R x b + inc P x (realPart P x (d x b)) - R x b =
        inc P x (realPart P x (d x b))
      abel
    · change R x (Complex.I • b) + inc P x (realPart P x (d x (Complex.I • b))) -
        R x (Complex.I • b) = inc P x (P.J x (realPart P x (d x b)))
      rw [map_smul (d x), realPart_I]
      abel

end

end ComplexFiberBundle.Geometry.Twisting.TwistedLifts