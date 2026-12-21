import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothVerticalAndBaseFrames
import NonlinearBKNMorphism.Geometry.ComplexBundles.QuotientFrameBlocks
import Mathlib.Geometry.Manifold.MFDeriv.Basic

noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology BigOperators

namespace ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open FrameAlgebra

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv:2602.13838v3, §2, around line 434.
The vertical subspace is P.T10, the base graph is pulled back along P.f,
and the quotient uses the conjugate of P.T10. Smooth quotient germs are
characterized by smooth local lifts in the complexified tangent. -/

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]

section Canonical

variable (P : ComplexFiberBundleOver B V X S Y)

abbrev QuotientFiber (x : X) := ComplexTangent B V x ⧸ barred (P.T10 x)

def realDifferential (x : X) : RealT B V x →ₗ[ℝ] B where
  toFun := fun a => bundleD (B := B) (V := V) P.f x a
  map_add' := by
    intro a b
    exact map_add (bundleD (B := B) (V := V) P.f x) a b
  map_smul' := by
    intro c a
    exact map_smul (bundleD (B := B) (V := V) P.f x) c a

def fiberDifferential (x : X) : ComplexTangent B V x →ₗ[ℂ] CVec B :=
  complexExtension (realDifferential P x)

theorem vertical_zero (x : X) (a : ComplexTangent B V x) (ha : a ∈ P.T10 x) :
    fiberDifferential P x a = 0 := by
  have hz (u : verticalSpace B V P.f x) :
      bundleD (B := B) (V := V) P.f x u.val = 0 := u.property
  have hgraph : ∃ u : verticalSpace B V P.f x,
      vec u.val (-(P.J x u).val) = a := by
    rcases ha with ⟨u, hu⟩
    first
    | exact ⟨u, hu⟩
    | exact ⟨u, Eq.symm hu⟩
    | refine ⟨u, ?_⟩
      apply vec_ext
      · first | exact hu.1 | exact hu.1.symm
      · first | exact hu.2 | exact hu.2.symm
    | refine ⟨⟨vr a, u⟩, ?_⟩
      apply vec_ext
      · rfl
      · first | exact hu | exact hu.symm
    | obtain ⟨hv, he⟩ := hu
      refine ⟨⟨u, hv⟩, ?_⟩
      first | exact he | exact he.symm
  obtain ⟨u, rfl⟩ := hgraph
  apply vec_ext
  · exact hz u
  · change bundleD (B := B) (V := V) P.f x (-(P.J x u).val) = 0
    rw [map_neg, hz (P.J x u), neg_zero]

def verticalInclusion (x : X) : P.T10 x →ₗ[ℂ] QuotientFiber P x :=
  (barred (P.T10 x)).mkQ.comp (P.T10 x).subtype

def baseProjection (x : X) : QuotientFiber P x →ₗ[ℂ] CVec B :=
  (barred (P.T10 x)).liftQ (fiberDifferential P x) (by
    intro a ha
    change fiberDifferential P x a = 0
    have h := vertical_zero P x (conjugateVec a) ha
    unfold fiberDifferential at h
    rw [extension_conjugate] at h
    have e := congrArg (fun t : CVec B => conjugateVec t) h
    simp only [conjugate_twice, conjugate_zero] at e
    exact e)

theorem projection_class (x : X) (a : ComplexTangent B V x) :
    baseProjection P x ((barred (P.T10 x)).mkQ a) = fiberDifferential P x a := rfl

theorem projection_inclusion (x : X) :
    (baseProjection P x).comp (verticalInclusion P x) = 0 := by
  apply LinearMap.ext
  intro a
  exact vertical_zero P x a.val a.property

/-- Germwise smoothness for the quotient by the conjugate vertical subbundle. -/
def SmoothQuotientAt (s : (y : X) → QuotientFiber P y) (x : X) : Prop :=
  ∃ a : (y : X) → ComplexTangent B V y, SmoothComplexAt B V a x ∧
    ∀ᶠ y in 𝓝 x, (barred (P.T10 y)).mkQ (a y) = s y

/-- The local data of an adapted frame. Smoothness of its coordinate inverse
and of its changes of frame will be proved from these hypotheses. -/
structure Patch where
  dom : Set X
  openDom : IsOpen dom
  m : ℕ
  n : ℕ
  k : Fin m → (y : X) → ComplexTangent B V y
  u : Fin n → X → CVec B
  h : Fin n ⊕ Fin n → (y : X) → ComplexTangent B V y
  kSmooth : ∀ y ∈ dom, ∀ i, SmoothComplexAt B V (k i) y
  kFrame : ∀ y ∈ dom, IsComplexFrame (P.T10 y : Set _) (fun i => k i y)
  uSmooth : ∀ y ∈ dom, ∀ j, SmoothBaseAt B V P.f (u j) y
  uFrame : ∀ y ∈ dom, IsComplexFrame (antiSpace B : Set _) (fun j => u j y)
  hSmooth : ∀ y ∈ dom, ∀ j, SmoothComplexAt B V (h j) y
  lifts : ∀ y ∈ dom, ∀ j : Fin n,
    fiberDifferential P y (h (Sum.inl j) y) = conjugateVec (u j y) ∧
    fiberDifferential P y (h (Sum.inr j) y) = u j y
  full : ∀ y ∈ dom, Function.Bijective (fullMap (fun i => k i y) (fun j => h j y))

theorem patches_cover (x : X) : ∃ A : Patch P, x ∈ A.dom := by
  obtain ⟨U, m, n, k, u, h, ho, hx, hs⟩ := existsSmoothVerticalAndBaseFrames P x
  let A : Patch P := {
    dom := U
    openDom := ho
    m := m
    n := n
    k := k
    u := u
    h := h
    kSmooth := fun y hy => (hs y hy).1
    kFrame := fun y hy => (hs y hy).2.1
    uSmooth := fun y hy => (hs y hy).2.2.1
    uFrame := fun y hy => (hs y hy).2.2.2.1
    hSmooth := fun y hy => (hs y hy).2.2.2.2.1
    lifts := fun y hy => (hs y hy).2.2.2.2.2.1
    full := fun y hy => (hs y hy).2.2.2.2.2.2.2 }
  exact ⟨A, hx⟩

end Canonical

section TangentCalculus

variable {x : X} {a b : (y : X) → ComplexTangent B V y}

private theorem smoothAdd (ha : SmoothComplexAt B V a x)
    (hb : SmoothComplexAt B V b x) :
    SmoothComplexAt B V (fun y => a y + b y) x := by
  obtain ⟨har, hai⟩ := ha
  obtain ⟨hbr, hbi⟩ := hb
  unfold SmoothTangentAt at har hai hbr hbi
  constructor
  · change SmoothTangentAt B V (fun y => vr (a y) + vr (b y)) x
    unfold SmoothTangentAt
    simp only [map_add]
    exact har.add hbr
  · change SmoothTangentAt B V (fun y => vi (a y) + vi (b y)) x
    unfold SmoothTangentAt
    simp only [map_add]
    exact hai.add hbi

private theorem smoothConjugate (ha : SmoothComplexAt B V a x) :
    SmoothComplexAt B V (fun y => conjugateVec (a y)) x := by
  obtain ⟨hr, hi⟩ := ha
  refine ⟨hr, ?_⟩
  change SmoothTangentAt B V (fun y => -(vi (a y))) x
  unfold SmoothTangentAt at hi ⊢
  simp only [map_neg]
  exact hi.neg

private theorem smoothScale (c : ℂ) (ha : SmoothComplexAt B V a x) :
    SmoothComplexAt B V (fun y => c • a y) x := by
  letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  obtain ⟨hr, hi⟩ := ha
  unfold SmoothTangentAt at hr hi
  have hc (r : ℝ) : SmoothValueAt 𝓘(ℝ, B × V) (fun _ : X => r) x :=
    contMDiffAt_const
  constructor
  · unfold SmoothTangentAt
    simp only [realPart_scale, map_sub, map_smul]
    exact (smoothScaleAt (hc c.re) hr).sub (smoothScaleAt (hc c.im) hi)
  · unfold SmoothTangentAt
    simp only [imagPart_scale, map_add, map_smul]
    exact (smoothScaleAt (hc c.re) hi).add (smoothScaleAt (hc c.im) hr)

private theorem smoothColumns {m : ℕ}
    (a : Fin m → (y : X) → ComplexTangent B V y) (c : Column m)
    (ha : ∀ i, SmoothComplexAt B V (a i) x) :
    SmoothComplexAt B V (fun y => frameMap (fun i => a i y) c) x := by
  have hs (s : Finset (Fin m)) :
      SmoothComplexAt B V (fun y => ∑ i ∈ s, c i • a i y) x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have hz : SmoothTangentAt B V (fun y : X => (0 : RealT B V y)) x := by
        unfold SmoothTangentAt
        simp only [map_zero]
        exact contMDiffAt_const
      exact ⟨hz, hz⟩
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact smoothAdd (smoothScale (c i) (ha i)) ih
  exact hs Finset.univ

private theorem chartD_injective (x : X) : Function.Injective (chartD B V x x) := by
  let I := 𝓘(ℝ, B × V)
  let e := chartAt (B × V) x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hf : ContMDiffAt I I ∞ e x := by
    have h : ContMDiffOn I I ∞ e e.source := by apply contMDiffOn_chart
    exact h.contMDiffAt (e.open_source.mem_nhds hx)
  have hg : ContMDiffAt I I ∞ e.symm (e x) := by
    have h : ContMDiffOn I I ∞ e.symm e.target := by apply contMDiffOn_chart_symm
    exact h.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))
  have hnear : (e.symm ∘ e) =ᶠ[𝓝 x] (id : X → X) := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  have heq : mfderiv I I (e.symm ∘ e) x = mfderiv I I (id : X → X) x := by
    apply hnear.mfderiv_eq
  have h := mfderiv_comp x (hg.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  rw [heq, mfderiv_id] at h
  have hl (u : RealT B V x) :
      mfderiv I I e.symm (e x) (chartD B V x x u) = u :=
    (DFunLike.congr_fun h u).symm
  intro u v huv
  exact (hl u).symm.trans ((congrArg (mfderiv I I e.symm (e x)) huv).trans (hl v))

def chartValues (x y : X) (a : ComplexTangent B V y) : (B × V) × (B × V) :=
  (chartD B V x y (vr a), chartD B V x y (vi a))

private theorem chartSmooth_iff :
    SmoothComplexAt B V a x ↔
      SmoothValueAt 𝓘(ℝ, B × V) (fun y => chartValues x y (a y)) x := by
  letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  exact (smoothPair_iff (I := 𝓘(ℝ, B × V))
    (f := fun y => chartValues x y (a y)) (x := x)).symm

end TangentCalculus

variable {P : ComplexFiberBundleOver B V X S Y}

namespace Patch

variable (A : Patch P) {x : X}

def totalMap (y : X) : TotalCoords A.m A.n →ₗ[ℂ] ComplexTangent B V y :=
  ambient (fun i => A.k i y) (fun j => A.h j y)

def kMap (y : X) : Column A.m →ₗ[ℂ] P.T10 y :=
  frameIn (P.T10 y) (fun i => A.k i y)

def uMap (y : X) : Column A.n →ₗ[ℂ] antiSpace B :=
  frameIn (antiSpace B) (fun j => A.u j y)

def sMap (y : X) : (Column A.n × Column A.n) →ₗ[ℂ] CVec B :=
  pairedBase (fun j => A.u j y)

def eMap (y : X) : QuotCoords A.m A.n →ₗ[ℂ] QuotientFiber P y :=
  quotientColumns (P.T10 y) (fun i => A.k i y) (fun j => A.h j y)

theorem totalBij (hx : x ∈ A.dom) : Function.Bijective (A.totalMap x) :=
  ambient_bijective (A.full x hx)

theorem kBij (hx : x ∈ A.dom) : Function.Bijective (A.kMap x) :=
  frameIn_bijective (A.kFrame x hx)

theorem uBij (hx : x ∈ A.dom) : Function.Bijective (A.uMap x) :=
  frameIn_bijective (A.uFrame x hx)

theorem sBij (hx : x ∈ A.dom) : Function.Bijective (A.sMap x) :=
  pairedBase_bijective (A.uFrame x hx)

theorem eBij (hx : x ∈ A.dom) : Function.Bijective (A.eMap x) :=
  quotientColumns_bijective (A.kFrame x hx) (A.totalBij hx)

theorem classTotal (hx : x ∈ A.dom) (c : TotalCoords A.m A.n) :
    (barred (P.T10 x)).mkQ (A.totalMap x c) = A.eMap x (c.1.2, c.2) :=
  class_ambient (A.kFrame x hx) (fun j => A.h j x) c

theorem classFormula (y : X) (v : Column A.m) (a b : Column A.n) :
    A.eMap y (v, (a, b)) = (barred (P.T10 y)).mkQ
      (frameMap (fun i => A.k i y) v +
        (frameMap (fun j => A.h (Sum.inl j) y) a +
         frameMap (fun j => A.h (Sum.inr j) y) b)) := rfl

theorem classVectors (y : X) :
    (∀ i, A.eMap y (unitColumn i, 0) = (barred (P.T10 y)).mkQ (A.k i y)) ∧
    (∀ j, A.eMap y (0, (unitColumn j, 0)) =
        (barred (P.T10 y)).mkQ (A.h (Sum.inl j) y) ∧
      A.eMap y (0, (0, unitColumn j)) =
        (barred (P.T10 y)).mkQ (A.h (Sum.inr j) y)) := by
  constructor
  · intro i
    change A.eMap y (unitColumn i, (0, 0)) = _
    rw [A.classFormula, columns_unit, map_zero, map_zero, add_zero, add_zero]
  · intro j
    constructor
    · rw [A.classFormula, map_zero, columns_unit, map_zero, zero_add, add_zero]
    · rw [A.classFormula, map_zero, map_zero, columns_unit, zero_add, zero_add]

theorem inclusion_formula (hx : x ∈ A.dom) (v : Column A.m) :
    verticalInclusion P x (A.kMap x v) = A.eMap x (v, 0) := by
  change (barred (P.T10 x)).mkQ (frameIn (P.T10 x) (fun i => A.k i x) v).val =
    (barred (P.T10 x)).mkQ (frameMap (fun i => A.k i x) v +
      liftColumns (fun j => A.h j x) 0)
  rw [frameIn_val (A.kFrame x hx), map_zero, add_zero]

theorem projection_formula (hx : x ∈ A.dom) (v : Column A.m)
    (w : Column A.n × Column A.n) :
    baseProjection P x (A.eMap x (v, w)) = A.sMap x w := by
  have hk : frameMap (fun i => A.k i x) v ∈ P.T10 x :=
    (frame_mem_iff (A.kFrame x hx) _).mpr ⟨v, rfl⟩
  change fiberDifferential P x (frameMap (fun i => A.k i x) v +
    liftColumns (fun j => A.h j x) w) = A.sMap x w
  rw [map_add, vertical_zero P x _ hk, zero_add]
  change fiberDifferential P x
      (frameMap (fun j => A.h (Sum.inl j) x) w.1 +
       frameMap (fun j => A.h (Sum.inr j) x) w.2) =
    frameMap (fun j => conjugateVec (A.u j x)) w.1 + frameMap (fun j => A.u j x) w.2
  have h₁ : (fun j => fiberDifferential P x (A.h (Sum.inl j) x)) =
      (fun j => conjugateVec (A.u j x)) := funext fun j => (A.lifts x hx j).1
  have h₂ : (fun j => fiberDifferential P x (A.h (Sum.inr j) x)) =
      (fun j => A.u j x) := funext fun j => (A.lifts x hx j).2
  rw [map_add, map_columns, map_columns, h₁, h₂]

theorem base_right (hx : x ∈ A.dom) (v : Column A.n) :
    A.sMap x (0, v) = (A.uMap x v).val := by
  change frameMap (fun j => conjugateVec (A.u j x)) 0 + frameMap (fun j => A.u j x) v =
    (frameIn (antiSpace B) (fun j => A.u j x) v).val
  rw [map_zero, zero_add, frameIn_val (A.uFrame x hx)]

private theorem totalSmooth (hx : x ∈ A.dom) (c : TotalCoords A.m A.n) :
    SmoothComplexAt B V (fun y => A.totalMap y c) x := by
  have hk := A.kSmooth x hx
  have hh := A.hSmooth x hx
  exact smoothAdd
    (smoothAdd
      (smoothColumns (fun i y => conjugateVec (A.k i y)) c.1.1
        (fun i => smoothConjugate (hk i)))
      (smoothColumns A.k c.1.2 hk))
    (smoothAdd
      (smoothColumns (fun j => A.h (Sum.inl j)) c.2.1 (fun j => hh (Sum.inl j)))
      (smoothColumns (fun j => A.h (Sum.inr j)) c.2.2 (fun j => hh (Sum.inr j))))

/-- Real matrix of the ambient synthesis in the fixed tangent chart at x. -/
def chartFamily (x y : X) : TotalCoords A.m A.n →ₗ[ℝ] ((B × V) × (B × V)) where
  toFun := fun c => chartValues x y (A.totalMap y c)
  map_add' := by
    intro c d
    change chartValues x y (A.totalMap y (c + d)) = _
    rw [map_add]
    apply Prod.ext
    · exact map_add (chartD B V x y) (vr (A.totalMap y c)) (vr (A.totalMap y d))
    · exact map_add (chartD B V x y) (vi (A.totalMap y c)) (vi (A.totalMap y d))
  map_smul' := by
    intro r c
    change chartValues x y (A.totalMap y (r • c)) = r • chartValues x y (A.totalMap y c)
    rw [← castRealSmul r c, map_smul]
    apply Prod.ext
    · change chartD B V x y (vr ((r : ℂ) • A.totalMap y c)) =
        r • chartD B V x y (vr (A.totalMap y c))
      rw [realPart_scale, Complex.ofReal_re, Complex.ofReal_im, zero_smul,
        sub_zero, map_smul]
    · change chartD B V x y (vi ((r : ℂ) • A.totalMap y c)) =
        r • chartD B V x y (vi (A.totalMap y c))
      rw [imagPart_scale, Complex.ofReal_re, Complex.ofReal_im, zero_smul,
        add_zero, map_smul]

theorem totalSmooth_iff (hx : x ∈ A.dom) (c : X → TotalCoords A.m A.n) :
    SmoothComplexAt B V (fun y => A.totalMap y (c y)) x ↔
      SmoothValueAt 𝓘(ℝ, B × V) c x := by
  letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  have hi : Function.Injective (A.chartFamily x x) := by
    intro u v h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply (A.totalBij hx).1
    apply vec_ext
    · apply chartD_injective (B := B) (V := V) x
      exact h₁
    · apply chartD_injective (B := B) (V := V) x
      exact h₂
  have hs (d : TotalCoords A.m A.n) :
      SmoothValueAt 𝓘(ℝ, B × V) (fun y => A.chartFamily x y d) x :=
    chartSmooth_iff.mp (A.totalSmooth hx d)
  rw [chartSmooth_iff]
  exact smoothSystemAt (A.chartFamily x) hs hi c

/-- The surviving coordinates are smooth exactly for quotient sections with
smooth local lifts. The converse inserts a zero in the discarded block. -/
theorem quotientSmooth_iff (hx : x ∈ A.dom) (s : (y : X) → QuotientFiber P y) :
    SmoothQuotientAt P s x ↔ SmoothValueAt 𝓘(ℝ, B × V)
      (fun y => decode (A.eMap y) (s y)) x := by
  constructor
  · rintro ⟨a, ha, he⟩
    let c : X → TotalCoords A.m A.n := fun y => decode (A.totalMap y) (a y)
    have hs : SmoothComplexAt B V (fun y => A.totalMap y (c y)) x := by
      apply chartSmooth_iff.mpr
      apply (chartSmooth_iff.mp ha).congr_of_eventuallyEq
      filter_upwards [A.openDom.mem_nhds hx] with y hy
      have h : A.totalMap y (c y) = a y := apply_decode (A.totalBij hy) _
      rw [h]
    have hc := (A.totalSmooth_iff hx c).mp hs
    have hd : SmoothValueAt 𝓘(ℝ, B × V) (fun y => ((c y).1.2, (c y).2)) x :=
      smoothPair_iff.mpr ⟨(smoothPair_iff.mp (smoothPair_iff.mp hc).1).2,
        (smoothPair_iff.mp hc).2⟩
    apply hd.congr_of_eventuallyEq
    filter_upwards [A.openDom.mem_nhds hx, he] with y hy hy'
    have e := A.classTotal hy (c y)
    have e' : A.totalMap y (c y) = a y := apply_decode (A.totalBij hy) _
    rw [e', hy'] at e
    rw [e, decode_apply (A.eBij hy)]
  · intro hs
    let c : X → QuotCoords A.m A.n := fun y => decode (A.eMap y) (s y)
    let d : X → TotalCoords A.m A.n := fun y => ((0, (c y).1), (c y).2)
    have hc : SmoothValueAt 𝓘(ℝ, B × V) c x := hs
    have hd : SmoothValueAt 𝓘(ℝ, B × V) d x :=
      smoothPair_iff.mpr ⟨smoothPair_iff.mpr ⟨contMDiffAt_const,
        (smoothPair_iff.mp hc).1⟩, (smoothPair_iff.mp hc).2⟩
    refine ⟨fun y => A.totalMap y (d y), (A.totalSmooth_iff hx d).mpr hd, ?_⟩
    filter_upwards [A.openDom.mem_nhds hx] with y hy
    rw [A.classTotal hy]
    exact apply_decode (A.eBij hy) (s y)

end Patch
end ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
end
