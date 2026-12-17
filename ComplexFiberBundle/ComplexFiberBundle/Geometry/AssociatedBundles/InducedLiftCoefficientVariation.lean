import ComplexFiberBundle.Geometry.HolomorphicConnections.RelativeLiftingTorsors
import ComplexFiberBundle.Geometry.AssociatedBundles.AssociatedAtlasConjugateLifts
import Mathlib.Tactic.Abel

noncomputable section

open scoped ContDiff
open NonlinearHodge.PaperGeometry.ComplexConnections
open NzLean.ComplexGeometry
open NzLean.ComplexGeometry.C219
open NzLean.ComplexGeometry.AdaptedLifts (holReal half_twice)
open NzLean.DifferentialGeometry.AssociatedAtlasConjugateLifts

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.DifferentialGeometry.InducedLiftCoefficientVariation

/- Li–Sheng, arXiv 2602.13838v3, §2, Associated bundles, proof of
Lemma 2.31, source line 1009. This module proves the vertical coefficient
identity in the first sentence of that proof. The associated quotient,
principal connections and induced lifts are those of
AssociatedAtlasConjugateLifts. The forms and their affine action are
those of Corollary 2.19. We explicitly evaluate the product charts,
their differential blocks and the real smoothness condition on the
principal transition functions. -/

universe u v w

variable {U V L : Type u}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
  [IsScalarTower ℝ ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedSpace ℂ L]
  [IsScalarTower ℝ ℂ L]

private lemma combineHalves (x y : V) :
    (2 : ℝ)⁻¹ • (x - y) + (2 : ℝ)⁻¹ • (x + y) = x := by
  rw [← smul_add, show x - y + (x + y) = x + x by abel, half_twice]

/-- The two projections have the signs and normalization of the
coefficients Aᵢ and Bᵢ-bar in the local principal connection formula. -/
theorem wirtingerParts (p : U →ₗ[ℝ] V) (b : U) :
    holReal p b = (2 : ℝ)⁻¹ • (p b - Complex.I • p (Complex.I • b)) ∧
    anti p b = (2 : ℝ)⁻¹ • (p b + Complex.I • p (Complex.I • b)) := by
  refine ⟨rfl, ?_⟩
  have other (x y : V) :
      x - (2 : ℝ)⁻¹ • (x - y) = (2 : ℝ)⁻¹ • (x + y) := by
    apply sub_eq_iff_eq_add.mpr
    exact (combineHalves x y).symm.trans (add_comm _ _)
  first
  | rfl
  | exact other (p b) (Complex.I • p (Complex.I • b))
  | simp [anti, holReal, other] <;> abel

/-- The entries evaluate the two types on a base vector and its
conjugate. J conjugates the second vertical value. -/
def J {T : Type*} (r : T → U → V × V) (x : T) (b : U) : V × Conj V :=
  ((r x b).1, toConj (r x b).2)

def decode {T : Type*} (r : T → U → V × Conj V) (x : T) (b : U) : V × V :=
  ((r x b).1, unbarVector (r x b).2)

theorem decode_J {T : Type*} (r : T → U → V × V) : decode (J r) = r := rfl

theorem J_add {T : Type*} (r s : T → U → V × V) :
    J (r + s) = J r + J s := rfl

theorem J_sub {T : Type*} (r s : T → U → V × V) :
    J (r - s) = J r - J s := by
  symm
  rw [sub_eq_iff_eq_add, ← J_add, sub_add_cancel]

/-- The two vertical projections of a complexified lift, with the
second projection returned to the original complex vector space. -/
def parts {T : Type*} (m : T → Full10 U V) (x : T) (b : U) : V × V :=
  (((m x).val b).1.2, (unbarVector ((m x).val b).2).2)

/-- The vertical coefficient family of the lift, in the direct sum of
the vertical space and its conjugate. -/
def c {T : Type*} (m : T → Full10 U V) : T → U → V × Conj V :=
  J (parts m)

section Atlas

variable {X S : Type u} {ι : Type v} {κ : Type w}
  [TopologicalSpace X] [TopologicalSpace S] {f : X → S}

def entries (Z : C219.Atlas f U V ι κ) (r : Z.Matrices)
    (x : Z.Point) (b : U) : V × V :=
  (Z.read10 r x b, Z.read01 r x b)

/-- The argument of the second matrix is the conjugate base vector. -/
theorem J_components (Z : C219.Atlas f U V ι κ) (r : Z.Matrices)
    (x : Z.Point) (b : U) :
    J (entries Z r) x b = (r.1 x b, toConj (r.2 x (toConj b))) := rfl

def coords (Z : C219.Atlas f U V ι κ) (x : Z.Point) : ι × U × V :=
  (x.1, Z.chart x.1 x.2.val)

def onAtlas (Z : C219.Atlas f U V ι κ)
    (m : ι → U × V → Full10 U V) (x : Z.Point) : Full10 U V :=
  m x.1 (Z.chart x.1 x.2.val)

theorem entries_ten (Z : C219.Atlas f U V ι κ) (m : Z.Point → Full10 U V) :
    parts m = entries Z (Z.tenCoeffs m) := by
  funext x b
  have h := Z.ten_values m x b
  exact Prod.ext h.1.symm h.2.symm

theorem entries_sub (Z : C219.Atlas f U V ι κ) (r s : Z.Matrices) :
    entries Z (r - s) = entries Z r - entries Z s := by
  funext x b
  change (Z.read10 (r - s) x b, Z.read01 (r - s) x b) = _
  rw [map_sub Z.read10, map_sub Z.read01] <;> rfl

/-- Both linear maps are recovered from all evaluations. Every vector
in the conjugate space is the conjugate of its unbarred vector. -/
theorem entries_injective (Z : C219.Atlas f U V ι κ) :
    Function.Injective (entries Z) := by
  intro r s h
  apply Prod.ext
  · ext x b
    exact congrArg Prod.fst (congrFun (congrFun h x) b)
  · ext x d
    exact congrArg Prod.snd (congrFun (congrFun h x) (unbarVector d))

theorem J_injective (Z : C219.Atlas f U V ι κ) :
    Function.Injective (fun β : Z.oneForms => J (entries Z β.val)) := by
  intro β γ h
  apply Subtype.ext
  apply entries_injective Z
  exact congrArg (fun r : Z.Point → U → V × Conj V => decode r) h

/-- Translation in the affine space of Corollary 2.19 has coefficient J. -/
theorem representsTranslation (Z : C219.Atlas f U V ι κ)
    (β : Z.oneForms) (p : Z.RHLC) :
    c (Z.translate β p).val - c p.val = J (entries Z β.val) := by
  have ht := ((corollary219 Z).1 ⟨p⟩).2.2.1 β p
  unfold c
  rw [sub_eq_iff_eq_add, entries_ten Z (Z.translate β p).val,
    entries_ten Z p.val, ht, ← J_add] <;> rfl

/-- Evaluate the three differential blocks of the atlas change. The
fiber derivative keeps the base coordinate fixed. The last derivative
keeps the fiber coordinate fixed and differentiates over the reals. -/
theorem chartDifferentials (Z : C219.Atlas f U V ι κ)
    (i j : ι) (x : X) :
    Z.baseJac i j x =
      fderiv ℂ (fun s : U => Z.base (Z.baseIndex j)
        ((Z.base (Z.baseIndex i)).symm s)) (Z.chart i x).1 ∧
    Z.fiberJac i j x =
      fderiv ℂ (fun z : V =>
        (Z.chart j ((Z.chart i).symm ((Z.chart i x).1,z))).2)
        (Z.chart i x).2 ∧
    Z.baseVariation i j x =
      fderiv ℝ (fun s : U =>
        (Z.chart j ((Z.chart i).symm (s,(Z.chart i x).2))).2)
        (Z.chart i x).1 := by
  exact ⟨rfl, rfl, rfl⟩

/-- The inhomogeneous terms are the two Wirtinger parts of the same
base derivative. They depend only on the coordinate change. -/
theorem chartShifts (Z : C219.Atlas f U V ι κ) (i j : ι)
    (x : ↥((Z.chart i).source ∩ (Z.chart j).source)) (b : U) :
    Z.shift10 i j x b = (2 : ℂ)⁻¹ • (Z.baseVariation i j x.val b -
      Complex.I • Z.baseVariation i j x.val (Complex.I • b)) ∧
    Z.shift01 i j x b = (2 : ℂ)⁻¹ • (Z.baseVariation i j x.val b +
      Complex.I • Z.baseVariation i j x.val (Complex.I • b)) := by
  exact ⟨rfl, rfl⟩

/-- The fiber differential acts on the first vertical summand and its
conjugate acts on the second vertical summand. -/
def VerticalLaw (Z : C219.Atlas f U V ι κ)
    (r : Z.Point → U → V × Conj V) : Prop :=
  ∀ (i j : ι) (x : ↥((Z.chart i).source ∩ (Z.chart j).source)) (b : U),
    r ⟨j, ⟨x.val, x.property.2⟩⟩ (Z.baseJac i j x.val b) =
      (Z.fiberJac i j x.val (r ⟨i, ⟨x.val, x.property.1⟩⟩ b).1,
       toConj (Z.fiberJac i j x.val
         (unbarVector (r ⟨i, ⟨x.val, x.property.1⟩⟩ b).2)))

theorem verticalOfForm (Z : C219.Atlas f U V ι κ) (β : Z.oneForms) :
    VerticalLaw Z (J (entries Z β.val)) := by
  have hm :
      (Z.read10 β.val ∈ Z.regular ∧ Z.patch (Z.read10 β.val) = 0) ∧
      (Z.read01 β.val ∈ Z.regular ∧ Z.patch (Z.read01 β.val) = 0) :=
    β.property
  intro i j x b
  have eval (g : Z.Values) (hg : Z.patch g = 0) :
      g ⟨j, ⟨x.val, x.property.2⟩⟩ (Z.baseJac i j x.val b) =
        Z.fiberJac i j x.val (g ⟨i, ⟨x.val, x.property.1⟩⟩ b) := by
    apply sub_eq_zero.mp
    exact congrArg (fun t : Z.Jumps => t i j x b) hg
  apply Prod.ext
  · exact eval _ hm.1.2
  · exact congrArg (fun v : V => toConj v) (eval _ hm.2.2)

/-- Transfer local smoothness, fiber holomorphy and the affine overlap
law to the coefficient conditions of Corollary 2.19. -/
private theorem goodFromLocal (Z : C219.Atlas f U V ι κ)
    {g : Z.Values} {t : Z.Jumps} (G : ι → U × V → U → V)
    (hrep : ∀ (x : Z.Point) (b : U),
      G x.1 (Z.chart x.1 x.2.val) b = g x b)
    (hs : ∀ i (p : U × V), p ∈ (Z.chart i).target → ∀ b : U,
      ContDiffAt ℝ ∞ (fun q : (U × V) × U => G i q.1 q.2) (p,b))
    (hh : ∀ i (p : U × V), p ∈ (Z.chart i).target → ∀ b : U,
      ContDiffAt ℂ ∞ (fun z => G i (p.1,z) b) p.2)
    (hp : ∀ (i j : ι) (x : ↥((Z.chart i).source ∩ (Z.chart j).source)) (b : U),
      G j (Z.chart j x.val) (Z.baseJac i j x.val b) =
        Z.fiberJac i j x.val (G i (Z.chart i x.val) b) + t i j x b) :
    Z.Good t g := by
  refine ⟨?_, ?_⟩
  · change Z.Regular g
    intro i
    refine ⟨fun q => G i q.1 q.2, ?_, ?_, ?_⟩
    · intro q hq
      exact (hs i q.1 hq.1 q.2).contDiffWithinAt
    · intro s b z hz
      exact ((hh i (s,z) hz b).differentiableAt (by simp)).differentiableWithinAt
    · intro y b
      exact hrep ⟨i,y⟩ b
  · funext i j x b
    change g ⟨j, ⟨x.val, x.property.2⟩⟩ (Z.baseJac i j x.val b) -
      Z.fiberJac i j x.val (g ⟨i, ⟨x.val, x.property.1⟩⟩ b) = t i j x b
    rw [← hrep, ← hrep, sub_eq_iff_eq_add, add_comm (t i j x b)]
    exact hp i j x b

private theorem goodFromCompatible (Z : C219.Atlas f U V ι κ)
    {r} (hr : AssociatedAtlasConjugateLifts.Compatible Z r)
    (w : Z.Matrices)
    (he : ∀ (x : Z.Point) (b : U),
      (mainValue (r x.1 (Z.chart x.1 x.2.val)) b,
       mixedValue (r x.1 (Z.chart x.1 x.2.val)) b) = entries Z w x b) :
    Z.Good Z.shift10 (Z.read10 w) ∧ Z.Good Z.shift01 (Z.read01 w) := by
  constructor
  · exact goodFromLocal Z (g := Z.read10 w) (t := Z.shift10)
      (fun i p b => mainValue (r i p) b)
      (fun x b => congrArg Prod.fst (he x b))
      (fun i p hp b => (hr.1 i p hp b).2.2.2.2.1)
      (fun i p hp b => (hr.1 i p hp b).2.2.1)
      (fun i j x b => (hr.2 i j x b).1)
  · exact goodFromLocal Z (g := Z.read01 w) (t := Z.shift01)
      (fun i p b => mixedValue (r i p) b)
      (fun x b => congrArg Prod.snd (he x b))
      (fun i p hp b => (hr.1 i p hp b).2.2.2.2.2)
      (fun i p hp b => (hr.1 i p hp b).2.2.2.1)
      (fun i j x b => (hr.2 i j x b).2)

/-- Subtraction cancels the common inhomogeneous chart terms. The
regularity conditions persist because they form a submodule. -/
private theorem matrixDifference (Z : C219.Atlas f U V ι κ)
    {r s : Z.Matrices}
    (hr : Z.Good Z.shift10 (Z.read10 r) ∧ Z.Good Z.shift01 (Z.read01 r))
    (hs : Z.Good Z.shift10 (Z.read10 s) ∧ Z.Good Z.shift01 (Z.read01 s)) :
    r - s ∈ Z.oneForms := by
  have homogeneous {g h : Z.Values} {t : Z.Jumps}
      (hg : Z.Good t g) (hh : Z.Good t h) : g - h ∈ Z.direction := by
    change (g - h ∈ Z.regular) ∧ Z.patch (g - h) = 0
    refine ⟨Z.regular.sub_mem hg.1 hh.1, ?_⟩
    rw [map_sub, hg.2, hh.2, sub_self]
  change (Z.read10 (r - s) ∈ Z.direction) ∧ (Z.read01 (r - s) ∈ Z.direction)
  rw [map_sub Z.read10, map_sub Z.read01]
  exact ⟨homogeneous hr.1 hs.1, homogeneous hr.2 hs.2⟩

end Atlas

section Associated

variable {S G P Y : Type u} {ι : Type v} {κ : Type w}
  [TopologicalSpace S] [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace P] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  {B : Charts S U ι}

/-- The transition gᵢⱼ is the group coordinate of section i in frame j. -/
theorem transitionInSections (D : Sections B G P) (i j : ι) (s : U) :
    D.transition i j s = D.coord j (D.sec i ((B.ch i).symm s)) := rfl

/-- At s the right-translated group chart sends g(s) to the identity
chart. The smoothness test uses real derivatives of every order and
allows arbitrary smooth principal transition functions. -/
theorem smoothInRightCharts (D : Sections B G P) (K : LieFrame G L) :
    D.Smooth K ↔
      ∀ (i j : ι) (s : U), s ∈ (B.ch i).target →
        (B.ch i).symm s ∈ (B.ch j).source →
        ContDiffAt ℝ ∞ (fun t : U =>
          K.e (D.transition i j t * (D.transition i j s)⁻¹)) s := Iff.rfl

/-- The translated transition takes its central value in the domain of
the identity chart of G. -/
theorem centeredTransition (D : Sections B G P) (K : LieFrame G L)
    (i j : ι) (s : U) :
    D.transition i j s * (D.transition i j s)⁻¹ ∈ K.e.source := by
  rw [mul_inv_cancel]
  exact K.one

/-- Evaluation of the associated product chart on a quotient class.
The equality follows from the imported descent of the fiber coordinate. -/
theorem boxOnRepresentative (D : Sections B G P) (F : Charts Y V κ)
    (i : ι × κ) (p : P) (y : Y) (hp : D.proj p ∈ (B.ch i.1).source) :
    D.box i.1 (F.ch i.2) (D.q (p,y)) =
      (B.ch i.1 (D.proj p), F.ch i.2 (D.coord i.1 p • y)) := by
  change (B.ch i.1 (D.proj p), F.ch i.2 (D.fiber i.1 (D.q (p,y)))) = _
  rw [D.fiber_q i.1 (p,y) hp] <;> rfl

/-- In two associated product charts the fiber coordinate changes by
the action of the principal transition at the current base point. -/
theorem boxChange (D : Sections B G P) (F : Charts Y V κ)
    (i j : ι × κ) (s : U) (hi : s ∈ (B.ch i.1).target)
    (hj : (B.ch i.1).symm s ∈ (B.ch j.1).source) (z : V) :
    D.box j.1 (F.ch j.2) ((D.box i.1 (F.ch i.2)).symm (s,z)) =
      (B.ch j.1 ((B.ch i.1).symm s),
       F.ch j.2 (D.transition i.1 j.1 s • (F.ch i.2).symm z)) := by
  have hp := D.sec_proj i.1 _ ((B.ch i.1).map_target hi)
  have hm : D.proj (D.sec i.1 ((B.ch i.1).symm s)) ∈ (B.ch j.1).source := by
    rw [hp]
    exact hj
  change D.box j.1 (F.ch j.2)
    (D.q (D.sec i.1 ((B.ch i.1).symm s), (F.ch i.2).symm z)) = _
  rw [boxOnRepresentative D F j (D.sec i.1 ((B.ch i.1).symm s))
    ((F.ch i.2).symm z) hm, hp] <;> rfl

/-- In the associated atlas, the vertical Jacobian is precisely the
complex differential of the fiber action with the base point fixed. -/
theorem fiberJacInFrame (D : Sections B G P) (F : Charts Y V κ)
    {f : D.Total Y → S} (Z : C219.Atlas f U V (ι × κ) ι)
    (hc : Z.chart = fun i => D.box i.1 (F.ch i.2))
    (i j : ι × κ) (x : D.Total Y)
    (hx : x ∈ (Z.chart i).source ∩ (Z.chart j).source) :
    Z.fiberJac i j x = fderiv ℂ
      (fun z : V => F.ch j.2
        (D.transition i.1 j.1 (Z.chart i x).1 • (F.ch i.2).symm z))
      (Z.chart i x).2 := by
  unfold C219.Atlas.fiberJac
  rw [hc] at hx ⊢
  change (D.f x ∈ (B.ch i.1).source ∧ D.fiber i.1 x ∈ (F.ch i.2).source) ∧
    (D.f x ∈ (B.ch j.1).source ∧ D.fiber j.1 x ∈ (F.ch j.2).source) at hx
  let s := B.ch i.1 (D.f x)
  have hi : s ∈ (B.ch i.1).target := (B.ch i.1).map_source hx.1.1
  have hj : (B.ch i.1).symm s ∈ (B.ch j.1).source := by
    change (B.ch i.1).symm (B.ch i.1 (D.f x)) ∈ (B.ch j.1).source
    rw [(B.ch i.1).left_inv hx.1.1]
    exact hx.2.1
  have e : (fun z : V => (D.box j.1 (F.ch j.2)
        ((D.box i.1 (F.ch i.2)).symm (s,z))).2) =
      (fun z : V => F.ch j.2 (D.transition i.1 j.1 s • (F.ch i.2).symm z)) := by
    funext z
    exact congrArg Prod.snd (boxChange D F i j s hi hj z)
  exact congrArg (fun g : V → V => fderiv ℂ g (D.box i.1 (F.ch i.2) x).2) e

/-- For σᵢ = σⱼg the adjoint action is the differential of conjugation
by the group coordinate g. -/
theorem adjointAtTransition (D : Sections B G P) (K : LieFrame G L)
    (i j : ι) (s : U) :
    let g := D.coord j (D.sec i ((B.ch i).symm s))
    Sections.adjoint K (D.transition i j s) =
      fderiv ℝ (fun t : L => K.e (g * K.e.symm t * g⁻¹)) (K.e 1) := rfl

/-- The group coordinate in the principal connection condition is
right translated by g(s)⁻¹. Its derivative on (b,0) supplies the
inhomogeneous term. The velocity ξ ranges over the whole Lie algebra. -/
theorem principalConnectionInFrames (D : Sections B G P) (K : LieFrame G L)
    (a : ι → U → U →L[ℝ] L) :
    D.IsPrincipalConnection K a ↔
      (∀ i s, s ∈ (B.ch i).target → ContDiffAt ℝ ∞ (a i) s) ∧
      ∀ i j s, s ∈ (B.ch i).target → (B.ch i).symm s ∈ (B.ch j).source →
        ∀ (b : U) (ξ : L),
          let g := D.transition i j
          a j (B.ch j ((B.ch i).symm s))
              (fderiv ℂ (fun t => B.ch j ((B.ch i).symm t)) s b) +
            fderiv ℝ (fun p : U × L =>
              K.e (g p.1 * K.e.symm p.2 * (g s)⁻¹)) (s,K.e 1) (b,ξ) =
          fderiv ℝ (fun t : L => K.e (g s * K.e.symm t * (g s)⁻¹))
            (K.e 1) (a i s b + ξ) := Iff.rfl

/-- Smooth real one-forms on S valued in ad P in the given principal
sections. Their coefficient change is the adjoint action. -/
def AdOneForm (D : Sections B G P) (K : LieFrame G L)
    (α : ι → U → U →L[ℝ] L) : Prop :=
  (∀ i s, s ∈ (B.ch i).target → ContDiffAt ℝ ∞ (α i) s) ∧
  ∀ i j s, s ∈ (B.ch i).target → (B.ch i).symm s ∈ (B.ch j).source →
    ∀ b : U,
      α j (B.ch j ((B.ch i).symm s))
          (fderiv ℂ (fun t => B.ch j ((B.ch i).symm t)) s b) =
        Sections.adjoint K (D.transition i j s) (α i s b)

theorem addPrincipal {D : Sections B G P} {K : LieFrame G L}
    {a α : ι → U → U →L[ℝ] L}
    (ha : D.IsPrincipalConnection K a) (hα : AdOneForm D K α) :
    D.IsPrincipalConnection K (a + α) := by
  refine ⟨?_, ?_⟩
  · intro i s hs
    exact (ha.1 i s hs).add (hα.1 i s hs)
  · intro i j s hi hj b ξ
    simp only [Pi.add_apply, ContinuousLinearMap.add_apply]
    rw [add_right_comm, ha.2 i j s hi hj b ξ, hα.2 i j s hi hj b,
      ← map_add, add_right_comm (a i s b) ξ (α i s b)]

/-- Subtracting principal forms cancels the right logarithmic
derivative and gives the homogeneous adjoint transition law. -/
theorem subPrincipal {D : Sections B G P} {K : LieFrame G L}
    {a' a : ι → U → U →L[ℝ] L}
    (ha' : D.IsPrincipalConnection K a') (ha : D.IsPrincipalConnection K a) :
    AdOneForm D K (a' - a) := by
  refine ⟨?_, ?_⟩
  · intro i s hs
    exact (ha'.1 i s hs).sub (ha.1 i s hs)
  · intro i j s hi hj b
    have h₁ := ha'.2 i j s hi hj b (0 : L)
    have h₂ := ha.2 i j s hi hj b (0 : L)
    rw [add_zero] at h₁ h₂
    simp only [Pi.sub_apply, ContinuousLinearMap.sub_apply]
    rw [map_sub, ← h₁, ← h₂] <;> abel

/-- These adjoint forms give all principal connection differences in
the section atlas. -/
theorem adOneForm_iff {D : Sections B G P} {K : LieFrame G L}
    {a α : ι → U → U →L[ℝ] L} (ha : D.IsPrincipalConnection K a) :
    AdOneForm D K α ↔ D.IsPrincipalConnection K (a + α) := by
  refine ⟨addPrincipal ha, ?_⟩
  intro hp
  have h := subPrincipal hp ha
  rw [show a + α - a = α by abel] at h
  exact h

/-- The signed orbit differential applied to the local real form.
The imported tau differentiates the action in direction (-ξ,0) at
(1,z), using the sign of the principal horizontal velocity. -/
def actionAt (K : LieFrame G L) (F : Charts Y V κ)
    (α : ι → U → U →L[ℝ] L) (z : (ι × κ) × U × V) : U →ₗ[ℝ] V :=
  vertical K α z.1.1 (F.ch z.1.2) z.2

/-- Product-coordinate evaluations of the two types of τ_*α.
The theorem below constructs the unique global form having these
entries in the associated product atlas. -/
def tauStar (K : LieFrame G L) (F : Charts Y V κ)
    (α : ι → U → U →L[ℝ] L) (z : (ι × κ) × U × V) (b : U) : V × V :=
  (holReal (actionAt K F α z) b, anti (actionAt K F α z) b)

/-- Complex linearity of the infinitesimal action commutes with both
Wirtinger projections. -/
theorem frameDescription (K : LieFrame G L) (F : Charts Y V κ)
    (α : ι → U → U →L[ℝ] L) (z : (ι × κ) × U × V) (b : U) :
    tauStar K F α z b =
      (tau K (F.ch z.1.2) z.2.2 (holReal (α z.1.1 z.2.1).toLinearMap b),
       tau K (F.ch z.1.2) z.2.2 (anti (α z.1.1 z.2.1).toLinearMap b)) := by
  let T := tau K (F.ch z.1.2) z.2.2
  let p := (α z.1.1 z.2.1).toLinearMap
  have hreal (r : ℝ) (v : L) : T (r • v) = r • T v :=
    (T.restrictScalars ℝ).map_smul r v
  change (holReal ((T.restrictScalars ℝ).comp p) b,
      anti ((T.restrictScalars ℝ).comp p) b) = (T (holReal p b), T (anti p b))
  simp [anti, holReal, hreal, map_smul, map_sub]

/-- Recombining the two types recovers the infinitesimal action on the
original real form at every fiber point. -/
theorem realAction (K : LieFrame G L) (F : Charts Y V κ)
    (α : ι → U → U →L[ℝ] L) (z : (ι × κ) × U × V) (b : U) :
    (tauStar K F α z b).1 + (tauStar K F α z b).2 =
      tau K (F.ch z.1.2) z.2.2 (α z.1.1 z.2.1 b) := by
  change holReal (actionAt K F α z) b + anti (actionAt K F α z) b =
    actionAt K F α z b
  have h := wirtingerParts (actionAt K F α z) b
  rw [h.1, h.2, combineHalves]

private lemma split_add (p q : U →ₗ[ℝ] V) (b : U) :
    (holReal (p + q) b, anti (p + q) b) =
      (holReal p b, anti p b) + (holReal q b, anti q b) := by
  apply Prod.ext
  · change holReal (p + q) b = holReal p b + holReal q b
    simp [holReal, smul_add, smul_sub] <;> abel
  · change anti (p + q) b = anti p b + anti q b
    simp [anti, holReal, smul_add, smul_sub] <;> abel

theorem tauStar_add (K : LieFrame G L) (F : Charts Y V κ)
    (a α : ι → U → U →L[ℝ] L) :
    tauStar K F (a + α) = tauStar K F a + tauStar K F α := by
  funext z b
  have h : actionAt K F (a + α) z = actionAt K F a z + actionAt K F α z := by
    apply LinearMap.ext
    intro v
    exact map_add (tau K (F.ch z.1.2) z.2.2)
      (a z.1.1 z.2.1 v) (α z.1.1 z.2.1 v)
  change (holReal (actionAt K F (a + α) z) b,
    anti (actionAt K F (a + α) z) b) = _
  rw [h]
  exact split_add (actionAt K F a z) (actionAt K F α z) b

/-- The induced lift formula has the prescribed normalization and the
conjugate vertical component occupies the second summand. -/
theorem principalLiftAt {K : LieFrame G L} {F : Charts Y V κ}
    {a : ι → U → U →L[ℝ] L} (h : SectionFormulas K F a)
    (i : ι × κ) (t : U × V) (b : U) :
    (lift10 K F a i t).val b =
      ((b, tau K (F.ch i.2) t.2
        ((2 : ℝ)⁻¹ • (a i.1 t.1 b - Complex.I • a i.1 t.1 (Complex.I • b)))),
       toConj ((0 : U), tau K (F.ch i.2) t.2
        ((2 : ℝ)⁻¹ • (a i.1 t.1 b + Complex.I • a i.1 t.1 (Complex.I • b))))) := by
  have ht := wirtingerParts (a i.1 t.1).toLinearMap b
  rw [(h i t b).1, ht.1, ht.2] <;> rfl

private lemma lift_parts {K : LieFrame G L} {F : Charts Y V κ}
    {a : ι → U → U →L[ℝ] L} (h : SectionFormulas K F a) :
    parts (Function.uncurry (lift10 K F a)) = tauStar K F a := by
  funext z b
  have ht := wirtingerParts (a z.1.1 z.2.1).toLinearMap b
  rw [frameDescription K F a z b, ht.1, ht.2]
  change (((lift10 K F a z.1 z.2).val b).1.2,
    (unbarVector ((lift10 K F a z.1 z.2).val b).2).2) = _
  rw [principalLiftAt h z.1 z.2 b] <;> rfl

/-- The separated blocks of the induced lift satisfy the regularity
and affine overlap equations of the actual coefficient matrices. -/
private theorem liftGood {X : Type u} [TopologicalSpace X] {f : X → S}
    (Z : C219.Atlas f U V (ι × κ) ι)
    {K : LieFrame G L} {F : Charts Y V κ} {a : ι → U → U →L[ℝ] L}
    (hs : SectionFormulas K F a) (hr : Relative10 Z (lift10 K F a)) :
    Z.Good Z.shift10 (Z.read10 (Z.tenCoeffs (onAtlas Z (lift10 K F a)))) ∧
    Z.Good Z.shift01 (Z.read01 (Z.tenCoeffs (onAtlas Z (lift10 K F a)))) := by
  unfold Relative10 at hr
  refine goodFromCompatible Z hr (Z.tenCoeffs (onAtlas Z (lift10 K F a))) ?_
  intro x b
  refine Eq.trans ?_ (congrFun (congrFun
    (entries_ten Z (onAtlas Z (lift10 K F a))) x) b)
  first
  | rfl
  | refine Eq.trans ?_ (congrFun (congrFun (lift_parts hs) (coords Z x)) b).symm
    simp only [lift10, Equiv.apply_symm_apply] <;> rfl

/-- The coefficient variation in the proof of Lemma 2.31.
The hypothesis on the principal transitions is real smoothness in the
right-translated identity charts. The conclusions exhibit the associated
product charts and their Jacobians, identify J with translation for every
global form, and prove c(A+α) - c(A) = J(τ_*α) for every principal
connection and every adjoint-valued smooth one-form. The final clause
constructs the unique global form with the infinitesimal-action entries
and compares its translation with the actual coefficient difference. -/
theorem verticalCoefficientVariation
    (D : Sections B G P) (K : LieFrame G L) (F : Charts Y V κ)
    (hD : ∀ (i j : ι) (s : U), s ∈ (B.ch i).target →
      (B.ch i).symm s ∈ (B.ch j).source →
      ContDiffAt ℝ ∞ (fun t : U =>
        K.e (D.transition i j t * (D.transition i j s)⁻¹)) s)
    (hF : HolAction K F) :
    let Z := Classical.choose (compatibleConjugateLifts D K F
      ((smoothInRightCharts D K).mpr hD) hF)
    Z.base = B.ch ∧ Z.baseIndex = Prod.fst ∧
    (Z.chart = fun i => D.box i.1 (F.ch i.2)) ∧
    (∀ (p : P) (g : G) (y : Y), D.q (D.act p g, y) = D.q (p, g • y)) ∧
    (∀ (i : ι × κ) (p : P) (y : Y), D.proj p ∈ (B.ch i.1).source →
      Z.chart i (D.q (p,y)) =
        (B.ch i.1 (D.proj p), F.ch i.2 (D.coord i.1 p • y))) ∧
    (∀ (i j : ι × κ) (s : U), s ∈ (B.ch i.1).target →
      (B.ch i.1).symm s ∈ (B.ch j.1).source → ∀ z : V,
      Z.chart j ((Z.chart i).symm (s,z)) =
        (B.ch j.1 ((B.ch i.1).symm s),
         F.ch j.2 (D.transition i.1 j.1 s • (F.ch i.2).symm z))) ∧
    (∀ (i j : ι × κ) (x : D.Total Y),
      Z.baseJac i j x = fderiv ℂ
        (fun s : U => B.ch j.1 ((B.ch i.1).symm s)) (Z.chart i x).1 ∧
      Z.fiberJac i j x = fderiv ℂ
        (fun z : V => (Z.chart j ((Z.chart i).symm ((Z.chart i x).1,z))).2)
        (Z.chart i x).2 ∧
      Z.baseVariation i j x = fderiv ℝ
        (fun s : U => (Z.chart j ((Z.chart i).symm (s,(Z.chart i x).2))).2)
        (Z.chart i x).1 ∧
      (x ∈ (Z.chart i).source ∩ (Z.chart j).source →
        Z.fiberJac i j x = fderiv ℂ
          (fun z : V => F.ch j.2
            (D.transition i.1 j.1 (Z.chart i x).1 • (F.ch i.2).symm z))
          (Z.chart i x).2)) ∧
    Function.Injective (fun β : Z.oneForms => J (entries Z β.val)) ∧
    (∀ β : Z.oneForms,
      (∀ (x : Z.Point) (b : U), J (entries Z β.val) x b =
        (β.val.1 x b, toConj (β.val.2 x (toConj b)))) ∧
      decode (J (entries Z β.val)) = entries Z β.val ∧
      VerticalLaw Z (J (entries Z β.val)) ∧
      ∀ p : Z.RHLC, c (Z.translate β p).val - c p.val = J (entries Z β.val)) ∧
    ∀ a : ι → U → U →L[ℝ] L, D.IsPrincipalConnection K a →
      Descends D K F Z a ∧ Relative10 Z (lift10 K F a) ∧
      (∀ α : ι → U → U →L[ℝ] L,
        AdOneForm D K α ↔ D.IsPrincipalConnection K (a + α)) ∧
      ∀ α : ι → U → U →L[ℝ] L, AdOneForm D K α →
        D.IsPrincipalConnection K (a + α) ∧
        Descends D K F Z (a + α) ∧ Relative10 Z (lift10 K F (a + α)) ∧
        c (Function.uncurry (lift10 K F (a + α))) -
          c (Function.uncurry (lift10 K F a)) = J (tauStar K F α) ∧
        decode (c (Function.uncurry (lift10 K F (a + α))) -
          c (Function.uncurry (lift10 K F a))) = tauStar K F α ∧
        VerticalLaw Z (J (fun x : Z.Point => tauStar K F α (coords Z x))) ∧
        ∃! β : Z.oneForms,
          entries Z β.val = (fun x : Z.Point => tauStar K F α (coords Z x)) ∧
          (∀ (x : Z.Point) (b : U),
            Z.read10 β.val x b + Z.read01 β.val x b =
              tau K (F.ch x.1.2) (Z.chart x.1 x.2.val).2
                (α x.1.1 (Z.chart x.1 x.2.val).1 b)) ∧
          c (onAtlas Z (lift10 K F (a + α))) - c (onAtlas Z (lift10 K F a)) =
            J (entries Z β.val) ∧
          ∀ p : Z.RHLC,
            c (onAtlas Z (lift10 K F (a + α))) - c (onAtlas Z (lift10 K F a)) =
              c (Z.translate β p).val - c p.val := by
  let hex := compatibleConjugateLifts D K F ((smoothInRightCharts D K).mpr hD) hF
  let Z := Classical.choose hex
  obtain ⟨hb, hi, hc, hq, hind⟩ := Classical.choose_spec hex
  have hbase : Z.base = B.ch := hb
  have hindex : Z.baseIndex = Prod.fst := hi
  have hchart : Z.chart = fun i => D.box i.1 (F.ch i.2) := hc
  refine ⟨hb, hi, hc, hq, ?_, ?_, ?_, J_injective Z, ?_, ?_⟩
  · intro i p y hp
    rw [hchart]
    exact boxOnRepresentative D F i p y hp
  · intro i j s hs ht z
    rw [hchart]
    exact boxChange D F i j s hs ht z
  · intro i j x
    have hd := chartDifferentials Z i j x
    refine ⟨?_, hd.2.1, hd.2.2, fiberJacInFrame D F Z hchart i j x⟩
    rw [hd.1, hbase, hindex] <;> rfl
  · intro β
    exact ⟨J_components Z β.val, decode_J _, verticalOfForm Z β,
      fun p => representsTranslation Z β p⟩
  · intro a ha
    obtain ⟨da, sa, ra, _⟩ := hind a ha
    refine ⟨da, ra, fun α => adOneForm_iff (α := α) ha, ?_⟩
    intro α hα
    have hp := addPrincipal ha hα
    obtain ⟨dp, sp, rp, _⟩ := hind (a + α) hp
    have hparts : parts (Function.uncurry (lift10 K F (a + α))) -
        parts (Function.uncurry (lift10 K F a)) = tauStar K F α := by
      rw [sub_eq_iff_eq_add, lift_parts sp, lift_parts sa, tauStar_add, add_comm]
    have e : c (Function.uncurry (lift10 K F (a + α))) -
        c (Function.uncurry (lift10 K F a)) = J (tauStar K F α) := by
      unfold c
      rw [← J_sub, hparts]
    have ga := liftGood Z sa ra
    have gp := liftGood Z sp rp
    let β : Z.oneForms :=
      ⟨Z.tenCoeffs (onAtlas Z (lift10 K F (a + α))) -
        Z.tenCoeffs (onAtlas Z (lift10 K F a)), matrixDifference Z gp ga⟩
    have hβ : entries Z β.val =
        (fun x : Z.Point => tauStar K F α (coords Z x)) := by
      change entries Z (Z.tenCoeffs (onAtlas Z (lift10 K F (a + α))) -
        Z.tenCoeffs (onAtlas Z (lift10 K F a))) = _
      rw [entries_sub, ← entries_ten Z (onAtlas Z (lift10 K F (a + α))),
        ← entries_ten Z (onAtlas Z (lift10 K F a))]
      funext x b
      exact congrFun (congrFun hparts (coords Z x)) b
    have hcβ : c (onAtlas Z (lift10 K F (a + α))) -
        c (onAtlas Z (lift10 K F a)) = J (entries Z β.val) := by
      rw [hβ]
      funext x b
      exact congrFun (congrFun e (coords Z x)) b
    refine ⟨hp, dp, rp, e, ?_, ?_, ?_⟩
    · rw [e, decode_J]
    · have hv := verticalOfForm Z β
      rw [hβ] at hv
      exact hv
    · refine ⟨β, ⟨hβ, ?_, hcβ, ?_⟩, ?_⟩
      · intro x b
        change (entries Z β.val x b).1 + (entries Z β.val x b).2 = _
        rw [hβ]
        exact realAction K F α (coords Z x) b
      · intro p
        exact hcβ.trans (representsTranslation Z β p).symm
      · intro γ hγ
        exact Subtype.ext (entries_injective Z (hγ.1.trans hβ.symm))

end Associated

end NzLean.DifferentialGeometry.InducedLiftCoefficientVariation

end