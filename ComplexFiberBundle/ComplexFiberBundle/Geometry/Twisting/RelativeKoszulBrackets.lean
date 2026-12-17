import ComplexFiberBundle.Geometry.Twisting.DolbeaultGraphTranslation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ComplexFiberBundle.Geometry.Twisting.TwistedLifts

noncomputable section

open scoped Manifold ContDiff
open TopologicalSpace
open NzLean.ComplexGeometry.Definition21

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv:2602.13838v3, Lemmas 4.9 and 6.8.
The calculations use the vertical Koszul formula in smooth real charts.
Both the mixed lifting bracket and the relative Lie derivative are tested
on smooth vertical sections. The chart and test-field lemmas establish
the geometric interpretation of these tests. -/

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

/-- Both real coordinates of the vertical complex section are smooth.
Sections may be extended arbitrarily outside the germ in question. -/
def VRegular (a : X) (U : ∀ x, Fiber P x) : Prop :=
  RegularAt a (verticalField P U) ∧ RegularAt a (verticalField P (turn P U))

private theorem turn_regular (a : X) (U : ∀ x, Fiber P x)
    (hu : VRegular P a U) : VRegular P a (turn P U) := by
  have hn : verticalField P (-U) = -verticalField P U := by
    funext y
    exact map_neg (inc P y) (U y)
  refine ⟨hu.2, ?_⟩
  rw [turn_turn P U, hn]
  exact regular_neg hu.1

/-- The vertical value of the bracket [R,U] in the chart centered at a.
For projectable R the retraction acts identically, as proved in br_value. -/
def br (a : X) (R : X → B × F) (U : ∀ x, Fiber P x) : Fiber P a :=
  project P H a (fieldD a (verticalField P U) (R a) -
    fieldD a R (verticalField P U a))

private theorem br_flip (a : X) (U Z : ∀ x, Fiber P x) :
    br P H a (verticalField P U) Z = -br P H a (verticalField P Z) U := by
  unfold br
  rw [← map_neg, neg_sub]

private theorem br_add (a : X) (R T : X → B × F) (U : ∀ x, Fiber P x)
    (p : RegularAt a R) (q : RegularAt a T) :
    br P H a (R + T) U = br P H a R U + br P H a T U := by
  unfold br
  rw [fieldD_add p q]
  simp only [Pi.add_apply, ContinuousLinearMap.add_apply, map_add, map_sub]
  abel

/-- The relative Lie derivative of the vertical complex structure. -/
def defect (a : X) (R : X → B × F) (U : ∀ x, Fiber P x) : Fiber P a :=
  br P H a R (turn P U) - P.J a (br P H a R U)

private theorem defect_add (a : X) (R T : X → B × F) (U : ∀ x, Fiber P x)
    (p : RegularAt a R) (q : RegularAt a T) :
    defect P H a (R + T) U = defect P H a R U + defect P H a T U := by
  unfold defect
  rw [br_add P H a R T (turn P U) p q, br_add P H a R T U p q, map_add (P.J a)]
  abel

/-- The lifting equation for a Dolbeault representative R+iT.
Its bracket with U+iJU has imaginary coordinate J times its real coordinate. -/
def BarLifts : Prop :=
  ∀ (a : X) (b : B) (R T : X → B × F), RegularAt a R → RegularAt a T →
    (∃ O : Set X, IsOpen O ∧ a ∈ O ∧ ∀ y ∈ O,
      barClass P y (R y) (T y) =
        H.op y (baseFrame (B := B) (P.f a) (P.f y) b)) →
    ∀ (U : ∀ x, Fiber P x), VRegular P a U →
      defect P H a R U + P.J a (defect P H a T U) = 0

/-- Representatives of the zero base vector include every vertical
(0,1) field. Their lifting equation gives the vertical Nijenhuis identity. -/
theorem nijenhuis (hbar : BarLifts P H) (a : X) (Z U : ∀ x, Fiber P x)
    (hz : VRegular P a Z) (hu : VRegular P a U) :
    defect P H a (verticalField P (turn P Z)) U =
      P.J a (defect P H a (verticalField P Z) U) := by
  have h : defect P H a (verticalField P Z) U +
      P.J a (defect P H a (verticalField P (turn P Z)) U) = 0 := by
    refine hbar a 0 (verticalField P Z) (verticalField P (turn P Z)) hz.1 hz.2 ?_ U hu
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ a, ?_⟩
    intro y _
    rw [map_zero (baseFrame (B := B) (P.f a) (P.f y)), map_zero (H.op y),
      ← barClass_zero P y]
    exact (barClass_eq P y _ _ 0 0).mpr ⟨Z y, sub_zero _, sub_zero _⟩
  have h' := congrArg (P.J a) h
  rw [map_add, P.square, map_zero, ← sub_eq_add_neg, sub_eq_zero] at h'
  exact h'.symm

abbrev VerticalMetric := (x : X) → Fiber P x →ₗ[ℝ] Fiber P x →ₗ[ℝ] ℝ

variable (g : VerticalMetric P)

def metricEntry (a : X) (U W : ∀ x, Fiber P x) (q : B × F) : ℝ :=
  let y := (chartAt (B × F) a).symm q
  g y (U y) (W y)

def dg (a : X) (R : X → B × F) (U W : ∀ x, Fiber P x) : ℝ :=
  fderiv ℝ (metricEntry P g a U W) ((chartAt (B × F) a) a) (R a)

/-- The exterior derivative along the fibers of ω(U,W) = g(JU,W). -/
def dOmega (a : X) (U Z W : ∀ x, Fiber P x) : ℝ :=
  dg P g a (verticalField P U) (turn P Z) W +
  dg P g a (verticalField P Z) U (turn P W) -
  dg P g a (verticalField P W) U (turn P Z) +
  g a (br P H a (verticalField P U) Z) (turn P W a) +
  g a (br P H a (verticalField P Z) W) (turn P U a) -
  g a (br P H a (verticalField P U) W) (turn P Z a)

/-- The real metric presentation of a smooth fiberwise Kähler form.
Closedness is required only on vertical arguments. -/
structure Kahler : Prop where
  smooth : ∀ (a : X) (U W : ∀ x, Fiber P x), VRegular P a U → VRegular P a W →
    ContDiffAt ℝ ∞ (metricEntry P g a U W) ((chartAt (B × F) a) a)
  symmetric : ∀ (a : X) (u w : Fiber P a), g a u w = g a w u
  positive : ∀ (a : X) (u : Fiber P a), u ≠ 0 → 0 < g a u u
  skewJ : ∀ (a : X) (u w : Fiber P a), g a (P.J a u) w = -g a u (P.J a w)
  closed : ∀ (a : X) (U Z W : ∀ x, Fiber P x),
    VRegular P a U → VRegular P a Z → VRegular P a W → dOmega P H g a U Z W = 0

/-- Twice the metric pairing of the fiber Levi-Civita derivative
of Z in direction U with W, by the Koszul formula. -/
def koszul (a : X) (U Z W : ∀ x, Fiber P x) : ℝ :=
  dg P g a (verticalField P U) Z W + dg P g a (verticalField P Z) U W -
  dg P g a (verticalField P W) U Z +
  g a (br P H a (verticalField P U) Z) (W a) -
  g a (br P H a (verticalField P Z) W) (U a) -
  g a (br P H a (verticalField P U) W) (Z a)

private theorem dg_swap (G : Kahler P H g) (a : X) (R : X → B × F)
    (U W : ∀ x, Fiber P x) : dg P g a R U W = dg P g a R W U := by
  have h : metricEntry P g a U W = metricEntry P g a W U := by
    funext q
    exact G.symmetric _ _ _
  unfold dg
  rw [h]

private theorem dg_neg_left (G : Kahler P H g) (a : X) (R : X → B × F)
    (U W : ∀ x, Fiber P x) (hu : VRegular P a U) (hw : VRegular P a W) :
    dg P g a R (-U) W = -dg P g a R U W := by
  have e : metricEntry P g a (-U) W = -metricEntry P g a U W := by
    funext q
    simp only [metricEntry, Pi.neg_apply, map_neg, LinearMap.neg_apply]
  have h := ((G.smooth a U W hu hw).differentiableAt (by simp)).hasFDerivAt
  unfold dg
  rw [e]
  exact congrArg (fun A : (B × F) →L[ℝ] ℝ => A (R a)) h.neg.fderiv

private theorem dg_neg_right (G : Kahler P H g) (a : X) (R : X → B × F)
    (U W : ∀ x, Fiber P x) (hu : VRegular P a U) (hw : VRegular P a W) :
    dg P g a R U (-W) = -dg P g a R U W := by
  rw [dg_swap P H g G a R U (-W), dg_neg_left P H g G a R W U hw hu,
    dg_swap P H g G a R W U]

private theorem torsion (G : Kahler P H g) (a : X) (U Z W : ∀ x, Fiber P x) :
    koszul P H g a U Z W - koszul P H g a Z U W =
      2 * g a (br P H a (verticalField P U) Z) (W a) := by
  unfold koszul
  rw [dg_swap P H g G a (verticalField P W) Z U,
    br_flip P H a Z U, map_neg, LinearMap.neg_apply]
  ring

private theorem metric_derivative (G : Kahler P H g) (a : X)
    (U Z W : ∀ x, Fiber P x) :
    koszul P H g a U Z W + koszul P H g a U W Z =
      2 * dg P g a (verticalField P U) Z W := by
  unfold koszul
  rw [dg_swap P H g G a (verticalField P U) W Z,
    br_flip P H a W Z, map_neg, LinearMap.neg_apply]
  ring

/-- Parallelism of J follows from the two exterior derivative equations
and the vertical Nijenhuis identity. -/
theorem leviCivitaJ (hbar : BarLifts P H) (G : Kahler P H g)
    (a : X) (U Z W : ∀ x, Fiber P x)
    (hu : VRegular P a U) (hz : VRegular P a Z) (hw : VRegular P a W) :
    koszul P H g a U (turn P Z) W = -koszul P H g a U Z (turn P W) := by
  have hj (v : Fiber P a) : g a (P.J a v) (turn P U a) = g a v (U a) := by
    rw [G.skewJ]
    change -g a v (P.J a (P.J a (U a))) = g a v (U a)
    rw [P.square, map_neg, neg_neg]
  have hk (v : Fiber P a) : g a (P.J a v) (U a) = -g a v (turn P U a) :=
    G.skewJ a v (U a)
  have hn : g a (defect P H a (verticalField P (turn P Z)) W) (turn P U a) =
      g a (defect P H a (verticalField P Z) W) (U a) :=
    (congrArg (fun v : Fiber P a => g a v (turn P U a))
      (nijenhuis P H hbar a Z W hz hw)).trans (hj _)
  unfold defect at hn
  simp only [map_sub, LinearMap.sub_apply, hj, hk] at hn
  have h₁ := G.closed a U Z W hu hz hw
  have h₂ := G.closed a U (turn P Z) (turn P W) hu
    (turn_regular P a Z hz) (turn_regular P a W hw)
  unfold dOmega at h₁ h₂
  rw [turn_turn P Z, turn_turn P W] at h₂
  rw [dg_neg_left P H g G a (verticalField P U) Z (turn P W) hz
        (turn_regular P a W hw),
    dg_neg_right P H g G a (verticalField P (turn P Z)) U W hu hw,
    dg_neg_right P H g G a (verticalField P (turn P W)) U Z hu hz] at h₂
  simp only [Pi.neg_apply, map_neg] at h₂
  unfold koszul
  linarith only [h₁, h₂, hn]

/-- The relative Lie derivative of the fundamental form. -/
def lieOmega (a : X) (R : X → B × F) (U W : ∀ x, Fiber P x) : ℝ :=
  dg P g a R (turn P U) W + g a (br P H a R U) (turn P W a) -
    g a (br P H a R W) (turn P U a)

/-- The lifting equation for R-iT paired against a vertical test field. -/
def mixed (a : X) (R T : X → B × F) (U W : ∀ x, Fiber P x) : ℝ :=
  g a (defect P H a R U - P.J a (defect P H a T U)) (W a)

def PreservesOmega (L : X → B →ₗ[ℝ] (B × F)) : Prop :=
  ∀ (a : X) (b : B) (U W : ∀ x, Fiber P x), VRegular P a U → VRegular P a W →
    lieOmega P H g a (sample P.f L a b) U W = 0

def Lifts (L : X → B →ₗ[ℝ] (B × F)) : Prop :=
  ∀ (a : X) (b : B) (U W : ∀ x, Fiber P x), VRegular P a U → VRegular P a W →
    mixed P H g a (sample P.f L a b) (sample P.f L a (Complex.I • b)) U W = 0

/-- Each coefficient has zero vertical covariant derivative, tested
against every smooth vertical field. -/
def Parallel (d : Forms P) : Prop :=
  ∀ (a : X) (b : B) (U W : ∀ x, Fiber P x), VRegular P a U → VRegular P a W →
    koszul P H g a U (column P d a b) W = 0

theorem lieOmega_add (a : X) (R T : X → B × F) (U W : ∀ x, Fiber P x)
    (p : RegularAt a R) (q : RegularAt a T) :
    lieOmega P H g a (R + T) U W =
      lieOmega P H g a R U W + lieOmega P H g a T U W := by
  unfold lieOmega dg
  rw [br_add P H a R T U p q, br_add P H a R T W p q]
  simp only [Pi.add_apply, map_add, LinearMap.add_apply]
  ring

theorem mixed_add (a : X) (R T A D : X → B × F) (U W : ∀ x, Fiber P x)
    (p : RegularAt a R) (q : RegularAt a T) (r : RegularAt a A) (t : RegularAt a D) :
    mixed P H g a (R + T) (A + D) U W =
      mixed P H g a R A U W + mixed P H g a T D U W := by
  unfold mixed
  rw [defect_add P H a R T U p q, defect_add P H a A D U r t, map_add (P.J a)]
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
  ring

theorem preserves_add_iff {L M : X → B →ₗ[ℝ] (B × F)}
    (sl : FamilySmooth P.f L) (sm : FamilySmooth P.f M)
    (hl : PreservesOmega P H g L) :
    PreservesOmega P H g (L + M) ↔ PreservesOmega P H g M := by
  have step (a : X) (b : B) (U W : ∀ x, Fiber P x)
      (hu : VRegular P a U) (hw : VRegular P a W) :
      lieOmega P H g a (sample P.f (L + M) a b) U W =
        lieOmega P H g a (sample P.f M a b) U W := by
    rw [sample_add, lieOmega_add P H g a _ _ U W (sl a b) (sm a b),
      hl a b U W hu hw, zero_add]
  constructor
  · intro h a b U W hu hw
    exact (step a b U W hu hw).symm.trans (h a b U W hu hw)
  · intro h a b U W hu hw
    exact (step a b U W hu hw).trans (h a b U W hu hw)

theorem lifts_add_iff {L M : X → B →ₗ[ℝ] (B × F)}
    (sl : FamilySmooth P.f L) (sm : FamilySmooth P.f M) (hl : Lifts P H g L) :
    Lifts P H g (L + M) ↔ Lifts P H g M := by
  have step (a : X) (b : B) (U W : ∀ x, Fiber P x)
      (hu : VRegular P a U) (hw : VRegular P a W) :
      mixed P H g a (sample P.f (L + M) a b)
          (sample P.f (L + M) a (Complex.I • b)) U W =
        mixed P H g a (sample P.f M a b) (sample P.f M a (Complex.I • b)) U W := by
    rw [sample_add P.f L M a b, sample_add P.f L M a (Complex.I • b),
      mixed_add P H g a _ _ _ _ U W (sl a b) (sm a b)
        (sl a (Complex.I • b)) (sm a (Complex.I • b)),
      hl a b U W hu hw, zero_add]
  constructor
  · intro h a b U W hu hw
    exact (step a b U W hu hw).symm.trans (h a b U W hu hw)
  · intro h a b U W hu hw
    exact (step a b U W hu hw).trans (h a b U W hu hw)

private theorem lieOmega_vertical (hbar : BarLifts P H) (G : Kahler P H g)
    (a : X) (Z U W : ∀ x, Fiber P x)
    (hz : VRegular P a Z) (hu : VRegular P a U) (hw : VRegular P a W) :
    2 * lieOmega P H g a (verticalField P Z) U W =
      koszul P H g a W Z (turn P U) - koszul P H g a U Z (turn P W) := by
  unfold lieOmega
  linarith only [metric_derivative P H g G a Z (turn P U) W,
    torsion P H g G a Z U (turn P W), torsion P H g G a Z W (turn P U),
    leviCivitaJ P H g hbar G a Z U W hz hu hw]

private theorem mixed_vertical (hbar : BarLifts P H) (G : Kahler P H g)
    (a : X) (Z U W : ∀ x, Fiber P x)
    (hz : VRegular P a Z) (hu : VRegular P a U) (hw : VRegular P a W) :
    mixed P H g a (verticalField P Z) (verticalField P (turn P Z)) U W =
      -koszul P H g a (turn P U) Z W - koszul P H g a U Z (turn P W) := by
  have h : mixed P H g a (verticalField P Z) (verticalField P (turn P Z)) U W =
      2 * g a (defect P H a (verticalField P Z) U) (W a) := by
    unfold mixed
    rw [nijenhuis P H hbar a Z U hz hu, P.square, sub_neg_eq_add,
      map_add, LinearMap.add_apply, two_mul]
  rw [h]
  unfold defect
  rw [map_sub, LinearMap.sub_apply, G.skewJ]
  change 2 * (g a (br P H a (verticalField P Z) (turn P U)) (W a) -
      -g a (br P H a (verticalField P Z) U) (turn P W a)) = _
  linarith only [torsion P H g G a Z (turn P U) W,
    torsion P H g G a Z U (turn P W), leviCivitaJ P H g hbar G a Z U W hz hu hw]

/-- The preservation equations at b and ib give the two symmetries of
the covariant derivative. The mixed lifting equation forces it to vanish. -/
theorem parallel_iff (hbar : BarLifts P H) (G : Kahler P H g)
    (d : Forms P) (hd : FamilySmooth P.f (displacement P d)) :
    Parallel P H g d ↔
      PreservesOmega P H g (displacement P d) ∧ Lifts P H g (displacement P d) := by
  have sv (a : X) (b : B) : VRegular P a (column P d a b) := by
    constructor
    · rw [← sample_displacement]
      exact hd a b
    · rw [← column_I, ← sample_displacement]
      exact hd a (Complex.I • b)
  have hω (a : X) (b : B) (U W : ∀ x, Fiber P x)
      (hu : VRegular P a U) (hw : VRegular P a W) :
      2 * lieOmega P H g a (sample P.f (displacement P d) a b) U W =
        koszul P H g a W (column P d a b) (turn P U) -
        koszul P H g a U (column P d a b) (turn P W) := by
    rw [sample_displacement]
    exact lieOmega_vertical P H g hbar G a (column P d a b) U W (sv a b) hu hw
  have hm (a : X) (b : B) (U W : ∀ x, Fiber P x)
      (hu : VRegular P a U) (hw : VRegular P a W) :
      mixed P H g a (sample P.f (displacement P d) a b)
          (sample P.f (displacement P d) a (Complex.I • b)) U W =
        -koszul P H g a (turn P U) (column P d a b) W -
          koszul P H g a U (column P d a b) (turn P W) := by
    rw [sample_displacement P d a b, sample_displacement P d a (Complex.I • b),
      column_I P d a b]
    exact mixed_vertical P H g hbar G a (column P d a b) U W (sv a b) hu hw
  constructor
  · intro h
    constructor
    · intro a b U W hu hw
      linarith only [hω a b U W hu hw,
        h a b W (turn P U) hw (turn_regular P a U hu),
        h a b U (turn P W) hu (turn_regular P a W hw)]
    · intro a b U W hu hw
      linarith only [hm a b U W hu hw,
        h a b (turn P U) W (turn_regular P a U hu) hw,
        h a b U (turn P W) hu (turn_regular P a W hw)]
  · rintro ⟨hs, hl⟩
    have firstSym (a : X) (b : B) (U W : ∀ x, Fiber P x)
        (hu : VRegular P a U) (hw : VRegular P a W) :
        koszul P H g a U (column P d a b) (turn P W) =
          koszul P H g a W (column P d a b) (turn P U) := by
      linarith only [hω a b U W hu hw, hs a b U W hu hw]
    have shiftColumn (a : X) (b : B) (U W : ∀ x, Fiber P x)
        (hu : VRegular P a U) (hw : VRegular P a W) :
        koszul P H g a U (column P d a b) W =
          -koszul P H g a U (column P d a ((-Complex.I) • b)) (turn P W) := by
      have t := leviCivitaJ P H g hbar G a U (column P d a ((-Complex.I) • b)) W
        hu (sv a ((-Complex.I) • b)) hw
      rw [← column_I, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] at t
      exact t
    have fullSym (a : X) (b : B) (U W : ∀ x, Fiber P x)
        (hu : VRegular P a U) (hw : VRegular P a W) :
        koszul P H g a U (column P d a b) W =
          koszul P H g a W (column P d a b) U := by
      rw [shiftColumn a b U W hu hw, shiftColumn a b W U hw hu,
        firstSym a ((-Complex.I) • b) U W hu hw]
    have vanishes (a : X) (b : B) (U W : ∀ x, Fiber P x)
        (hu : VRegular P a U) (hw : VRegular P a W) :
        koszul P H g a U (column P d a b) (turn P W) = 0 := by
      linarith only [hm a b U W hu hw, hl a b U W hu hw,
        firstSym a b U W hu hw, fullSym a b (turn P U) W (turn_regular P a U hu) hw]
    intro a b U W hu hw
    rw [shiftColumn a b U W hu hw, vanishes a ((-Complex.I) • b) U W hu hw,
      neg_zero]

end

end ComplexFiberBundle.Geometry.Twisting.TwistedLifts