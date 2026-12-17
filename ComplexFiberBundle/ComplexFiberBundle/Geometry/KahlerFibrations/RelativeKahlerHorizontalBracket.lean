import ComplexFiberBundle.Geometry.HolomorphicConnections.MixedBracket
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Tactic.Abel

noncomputable section

open Complex Filter VectorField
open scoped Manifold ContDiff Topology BigOperators
open NonlinearHodge.PaperGeometry

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace NzLean.RelativelyKahlerFibrations.Example416

/- Li–Sheng, arXiv 2602.13838v3, §4, Example 4.16, CNCSBracket_eq.
   We use the local unitary-frame formulation of complex nilpotence
   from Rollenske, Tomassini and Wang, Definitions 3.5 and 5.4.
   In holomorphic projection coordinates the vertical tangent space is
   the kernel of the first projection. The remaining step after the
   imported mixed-bracket identity is to exclude a vertical holomorphic
   component for fields with varying coefficients. We prove this using
   orthogonal projection, the real Lie brackets and the Leibniz rule. -/

abbrev TangentForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X : Type*) [TopologicalSpace X] [ChartedSpace E X] :=
  ∀ x : X, TangentSpace 𝓘(ℂ,E) x → TangentSpace 𝓘(ℂ,E) x → ℝ

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

section Coordinates

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

def HolomorphicChart (e : OpenPartialHomeomorph X E) : Prop :=
  MDifferentiableOn 𝓘(ℂ,E) 𝓘(ℂ,E) (e : X → E) e.source ∧
  MDifferentiableOn 𝓘(ℂ,E) 𝓘(ℂ,E) (e.symm : E → X) e.target

/-- Pullback of the real two-form by the inverse coordinate map. -/
def chartForm (Ω : TangentForm E X) (e : OpenPartialHomeomorph X E)
    (q u v : E) : ℝ :=
  Ω (e.symm q)
    (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (e.symm : E → X) q u)
    (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (e.symm : E → X) q v)

end Coordinates

/-- The Hermitian pairing on (1,0) vectors, using the identification
    u ↦ (u - iJu)/2 of the real tangent space with the holomorphic one. -/
def pairing (Ω : E → E → E → ℝ) (q u v : E) : ℂ :=
  (2 : ℂ)⁻¹ * ((Ω q u (I • v) : ℂ) - I * (Ω q u v : ℂ))

structure HermitianPairing (h : E → E → ℂ) : Prop where
  addLeft : ∀ x y z : E, h (x + y) z = h x z + h y z
  smulLeft : ∀ (a : ℂ) (x y : E), h (a • x) y = a * h x y
  swap : ∀ x y : E, h x y = star (h y x)

/-- Smoothness is tested on smooth local fields. The cyclic derivative
    is the exterior derivative in a coordinate chart. -/
structure ClosedOneOneAt (Ω : E → E → E → ℝ) (p : E) : Prop where
  herm : HermitianPairing (pairing Ω p)
  smooth : ∀ U W : E → E, ContDiffAt ℝ ∞ U p → ContDiffAt ℝ ∞ W p →
    ContDiffAt ℝ ∞ (fun q => pairing Ω q (U q) (W q)) p
  closed : ∀ u v w : E,
    fderiv ℝ (fun q => Ω q v w) p u +
      fderiv ℝ (fun q => Ω q w u) p v +
      fderiv ℝ (fun q => Ω q u v) p w = 0

private def testCovector {h : E → E → ℂ} (hh : HermitianPairing h)
    (v : E) : E →ₗ[ℂ] ℂ where
  toFun u := h u v
  map_add' := fun x y => hh.addLeft x y v
  map_smul' := fun a x => hh.smulLeft a x v

private def frameProjection {h : E → E → ℂ} (hh : HermitianPairing h)
    {n : ℕ} (Y : Fin n → E) : E →ₗ[ℂ] E where
  toFun u := ∑ k, h u (Y k) • Y k
  map_add' := by
    intro u v
    simp only [hh.addLeft, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro a u
    change (∑ k, h (a • u) (Y k) • Y k) = a • ∑ k, h u (Y k) • Y k
    simp only [hh.smulLeft, mul_smul, Finset.smul_sum]

def rotate (U : E → E) (q : E) : E := I • U q

/-- Real and imaginary parts of the two complexified Lie brackets in
    CNCSBracket_eq, with the common nonzero factor 1/4 removed. -/
def CNCSBrackets (U W : E → E) (p : E) : Prop :=
  lieBracket ℝ U W p - lieBracket ℝ (rotate U) (rotate W) p = 0 ∧
  lieBracket ℝ U (rotate W) p + lieBracket ℝ (rotate U) W p = 0 ∧
  lieBracket ℝ U W p + lieBracket ℝ (rotate U) (rotate W) p = 0 ∧
  lieBracket ℝ U (rotate W) p - lieBracket ℝ (rotate U) W p = 0

private theorem productDerivative {a : E → ℂ} {Y : E → E} {p : E}
    (ha : DifferentiableAt ℝ a p) (hy : DifferentiableAt ℝ Y p) (v : E) :
    fderiv ℝ (fun q => a q • Y q) p v =
      a p • fderiv ℝ Y p v + fderiv ℝ a p v • Y p := by
  have hd := congrArg (fun L : E →L[ℝ] E => L v)
    (ha.hasFDerivAt.smul hy.hasFDerivAt).fderiv
  change fderiv ℝ (a • Y : E → E) p v = _
  simpa [add_comm] using hd

private theorem rotateDerivative {U : E → E} {p : E}
    (hu : DifferentiableAt ℝ U p) (v : E) :
    fderiv ℝ (rotate U) p v = I • fderiv ℝ U p v := by
  have hi := hasFDerivAt_const (𝕜 := ℝ) I p
  unfold rotate
  rw [productDerivative hi.differentiableAt hu v, hi.fderiv]
  simp

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem mixedCancellation {a b c d : E}
    (hr : a - c + (I • b - I • d) = 0)
    (hi : I • a - d - (b - I • c) = 0) : b = I • a := by
  have hr' := congrArg (fun v : E => I • v) hr
  simp only [smul_add, smul_sub, ← mul_smul, Complex.I_mul_I,
    neg_one_smul, smul_zero] at hr'
  have ht : (2 : ℂ) • (I • a - b) = 0 := by
    rw [two_smul]
    calc
      _ = (I • a - I • c + (-b - (-d))) +
          (I • a - d - (b - I • c)) := by abel
      _ = 0 := by rw [hr', hi, add_zero]
  have hz := congrArg (fun v : E => (2 : ℂ)⁻¹ • v) ht
  simp only [← mul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0),
    one_smul, smul_zero] at hz
  exact (sub_eq_zero.mp hz).symm

/-- The holomorphic component of the conjugate mixed bracket. The
    derivatives of U cancel, so only the value of U at p enters. -/
private theorem mixedCR {U W : E → E} {p : E}
    (hu : DifferentiableAt ℝ U p) (hw : DifferentiableAt ℝ W p)
    (h : CNCSBrackets U W p) :
    fderiv ℝ W p (I • U p) = I • fderiv ℝ W p (U p) := by
  unfold CNCSBrackets at h
  obtain ⟨_, _, hr, hi⟩ := h
  unfold lieBracket at hr hi
  rw [rotateDerivative hw, rotateDerivative hu] at hr hi
  exact mixedCancellation hr hi

private theorem splitScalar (a : ℂ) (v : E) :
    a • v = a.re • v + a.im • (I • v) := by
  have hr (r : ℝ) (u : E) : (r : ℂ) • u = r • u := by
    change (algebraMap ℝ ℂ r) • u = r • u
    rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
  calc
    a • v = ((a.re : ℂ) + (a.im : ℂ) * I) • v := by
      rw [Complex.re_add_im]
    _ = _ := by rw [add_smul, mul_smul, hr, hr]

private theorem mapComplexScalar (D : E →L[ℝ] E) {v : E}
    (hv : D (I • v) = I • D v) (a : ℂ) : D (a • v) = a • D v := by
  rw [splitScalar a v, splitScalar a (D v), map_add, map_smul, map_smul, hv]

/-- Complex span permits arbitrary coefficients in the vertical field. -/
private def complexDirections (D : E →L[ℝ] E) : Submodule ℂ E where
  carrier := {v | D (I • v) = I • D v}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    change D (I • u) = I • D u at hu
    change D (I • v) = I • D v at hv
    change D (I • (u + v)) = I • D (u + v)
    simp only [smul_add, map_add, hu, hv]
  smul_mem' := by
    intro a v hv
    change D (I • v) = I • D v at hv
    change D (I • (a • v)) = I • D (a • v)
    rw [← mul_smul, mapComplexScalar D hv (I * a),
      mapComplexScalar D hv a, ← mul_smul]

/-- This is -2i times the antiholomorphic derivative of Y in direction w. -/
private def defect (Y : E → E) (p w : E) : E :=
  fderiv ℝ Y p (I • w) - I • fderiv ℝ Y p w

omit [IsScalarTower ℝ ℂ E] in
private theorem defectAdd {Y Z : E → E} {p : E}
    (hy : DifferentiableAt ℝ Y p) (hz : DifferentiableAt ℝ Z p) (w : E) :
    defect (fun q => Y q + Z q) p w = defect Y p w + defect Z p w := by
  have hd : fderiv ℝ (fun q => Y q + Z q) p =
      fderiv ℝ Y p + fderiv ℝ Z p :=
    (hy.hasFDerivAt.add hz.hasFDerivAt).fderiv
  unfold defect
  rw [hd]
  simp only [add_apply, smul_add]
  abel

/-- Leibniz's formula leaves a scalar multiple of the same horizontal
    frame vector once its mixed bracket vanishes. -/
private theorem defectScalar {a : E → ℂ} {Y : E → E} {p w : E}
    (ha : DifferentiableAt ℝ a p) (hy : DifferentiableAt ℝ Y p)
    (hc : fderiv ℝ Y p (I • w) = I • fderiv ℝ Y p w) :
    defect (fun q => a q • Y q) p w =
      (fderiv ℝ a p (I • w) - I * fderiv ℝ a p w) • Y p := by
  unfold defect
  rw [productDerivative ha hy (I • w), productDerivative ha hy w, hc,
    smul_add, sub_smul, mul_smul, smul_comm (a p) I (fderiv ℝ Y p w)]
  abel

private theorem sumDefect {ι : Type*} {p w : E} (s : Finset ι)
    (H : Submodule ℂ E) (a : ι → E → ℂ) (Y : ι → E → E)
    (ha : ∀ k, ContDiffAt ℝ ∞ (a k) p)
    (hy : ∀ k, ContDiffAt ℝ ∞ (Y k) p)
    (hm : ∀ k, Y k p ∈ H)
    (hc : ∀ k, fderiv ℝ (Y k) p (I • w) = I • fderiv ℝ (Y k) p w) :
    ContDiffAt ℝ ∞ (fun q => ∑ k ∈ s, a k q • Y k q) p ∧
      defect (fun q => ∑ k ∈ s, a k q • Y k q) p w ∈ H := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      refine ⟨?_, ?_⟩
      · apply contDiffAt_const
      · unfold defect
        rw [(hasFDerivAt_const (𝕜 := ℝ) (0 : E) p).fderiv]
        simp
  | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      have hu : ContDiffAt ℝ ∞ (fun q => a k q • Y k q) p :=
        (ha k).smul (hy k)
      refine ⟨hu.add ih.1, ?_⟩
      rw [defectAdd (hu.differentiableAt (by simp))
        (ih.1.differentiableAt (by simp)) w,
        defectScalar ((ha k).differentiableAt (by simp))
          ((hy k).differentiableAt (by simp)) (hc k)]
      exact H.add_mem (H.smul_mem _ (hm k)) ih.2

end Model

section Splitting

variable {B V : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

def VerticalPositive (h : B × V → B × V → ℂ) : Prop :=
  ∀ v : V, v ≠ 0 → 0 < (h (0, v) (0, v)).re

def Horizontal (h : B × V → B × V → ℂ) (u : B × V) : Prop :=
  ∀ v : V, h u (0, v) = 0

/-- The vertical coefficient of the orthogonal lift of b. Its existence
    and uniqueness on the chart are proved below. -/
def liftCoefficient (g : B × V → B × V → B × V → ℂ) (b : B) (p : B × V) : V := by
  classical
  exact if h : ∃ v : V, Horizontal (g p) (b, v) then h.choose else 0

/-- The graph is the metric orthogonal splitting. Its coefficient is
    smooth and holomorphic in the fiber variables. The last equation is
    the relative Dolbeault equation of Lemma 2.15. -/
def HolomorphicLiftAt (g : B × V → B × V → B × V → ℂ)
    (p : B × V) (b : B) : Prop :=
  (∀ v : V, Horizontal (g p) (b, v) ↔ v = liftCoefficient g b p) ∧
  ContDiffAt ℝ ∞ (liftCoefficient g b) p ∧
  DifferentiableAt ℂ (fun z => liftCoefficient g b (p.1, z)) p.2 ∧
  ∀ w : V, LocalDolbeault.dbar (liftCoefficient g b) p (0, w) = 0

/-- The local unitary frame of the complex nilpotent structure along
    ker(df). Horizontality of the complementary fields is derived below. -/
structure NilFrameAt {m n : ℕ} (g : B × V → B × V → B × V → ℂ)
    (F : (Fin m ⊕ Fin n) → B × V → B × V) (p : B × V) : Prop where
  smooth : ∀ i, ContDiffAt ℝ ∞ (F i) p
  orthonormal : ∀ i j, g p (F i p) (F j p) = if i = j then 1 else 0
  spanAll : ∀ u : B × V, u ∈ Submodule.span ℂ (Set.range fun i => F i p)
  vertical : ∀ j : Fin m, (F (.inl j) p).1 = 0
  spanVertical : ∀ w : V, ((0 : B), w) ∈
    Submodule.span ℂ (Set.range fun j : Fin m => F (.inl j) p)
  brackets : ∀ (j : Fin m) (k : Fin m ⊕ Fin n), CNCSBrackets (F (.inl j)) (F k) p

private def horizontalSpace {h : B × V → B × V → ℂ}
    (hh : HermitianPairing h) : Submodule ℂ (B × V) where
  carrier := {u | Horizontal h u}
  zero_mem' := by
    intro v
    exact map_zero (testCovector hh ((0 : B), v))
  add_mem' := by
    intro u v hu hv z
    rw [hh.addLeft, hu z, hv z, add_zero]
  smul_mem' := by
    intro a u hu v
    rw [hh.smulLeft, hu v, mul_zero]

omit [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
private theorem verticalZero {h : B × V → B × V → ℂ}
    (hp : VerticalPositive h) {v : V} (hv : Horizontal h (0, v)) : v = 0 := by
  by_contra hn
  have ht := hp v hn
  rw [hv v] at ht
  exact (lt_irrefl (0 : ℝ)) ht

omit [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem uniqueLift {h : B × V → B × V → ℂ}
    (hh : HermitianPairing h) (hp : VerticalPositive h)
    {b : B} {v z : V} (hv : Horizontal h (b, v)) (hz : Horizontal h (b, z)) :
    v = z := by
  have hv' : (b, v) ∈ horizontalSpace hh := hv
  have hz' : (b, z) ∈ horizontalSpace hh := hz
  have hd := (horizontalSpace hh).sub_mem hv' hz'
  change (b - b, v - z) ∈ horizontalSpace hh at hd
  rw [sub_self] at hd
  exact sub_eq_zero.mp (verticalZero (v := v - z) hp hd)

variable {m n : ℕ} {p : B × V}
  {g : B × V → B × V → B × V → ℂ}
  {F : (Fin m ⊕ Fin n) → B × V → B × V}

omit [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V] in
private theorem complementaryHorizontal (hh : HermitianPairing (g p))
    (hf : NilFrameAt g F p) (k : Fin n) :
    F (.inr k) p ∈ horizontalSpace hh := by
  have hker : Submodule.span ℂ (Set.range fun j : Fin m => F (.inl j) p) ≤
      LinearMap.ker (testCovector hh (F (.inr k) p)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    change g p (F (.inl j) p) (F (.inr k) p) = 0
    simp [hf.orthonormal]
  change Horizontal (g p) (F (.inr k) p)
  intro v
  have hv : g p (0, v) (F (.inr k) p) = 0 := hker (hf.spanVertical v)
  rw [hh.swap, hv, star_zero]

omit [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V] in
/-- Orthogonal projection onto the complementary frame preserves the
    base coordinate, as can be checked on the entire unitary frame. -/
private theorem projectionBase (hh : HermitianPairing (g p))
    (hf : NilFrameAt g F p) (u : B × V) :
    (frameProjection hh (fun k : Fin n => F (.inr k) p) u).1 = u.1 := by
  let P := frameProjection hh (fun k : Fin n => F (.inr k) p)
  let D : (B × V) →ₗ[ℂ] B :=
    (LinearMap.fst ℂ B V).comp P - LinearMap.fst ℂ B V
  have hker : Submodule.span ℂ (Set.range fun i => F i p) ≤ LinearMap.ker D := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change (P (F i p)).1 - (F i p).1 = 0
    apply sub_eq_zero.mpr
    cases i with
    | inl j =>
        have hj : P (F (.inl j) p) = 0 := by
          change (∑ k : Fin n, g p (F (.inl j) p) (F (.inr k) p) •
            F (.inr k) p) = 0
          simp [hf.orthonormal]
        rw [hj]
        exact (hf.vertical j).symm
    | inr k =>
        have hk : P (F (.inr k) p) = F (.inr k) p := by
          change (∑ l : Fin n, g p (F (.inr k) p) (F (.inr l) p) •
            F (.inr l) p) = F (.inr k) p
          rw [Finset.sum_eq_single k]
          · simp [hf.orthonormal]
          · intro l _ hl
            simp [hf.orthonormal, Ne.symm hl]
          · simp
        rw [hk]
  exact sub_eq_zero.mp (show (P u).1 - u.1 = 0 from hker (hf.spanAll u))

omit [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V] in
private theorem projectionFormula (hh : HermitianPairing (g p))
    (hp : VerticalPositive (g p)) (hf : NilFrameAt g F p) (z : B × V) :
    Horizontal (g p) (z.1, liftCoefficient g z.1 p) ∧
    (z.1, liftCoefficient g z.1 p) =
      ∑ k : Fin n, g p z (F (.inr k) p) • F (.inr k) p := by
  classical
  let u := frameProjection hh (fun k : Fin n => F (.inr k) p) z
  have hu : u ∈ horizontalSpace hh := by
    change (∑ k : Fin n, g p z (F (.inr k) p) • F (.inr k) p) ∈
      horizontalSpace hh
    exact (horizontalSpace hh).sum_mem fun k _ =>
      (horizontalSpace hh).smul_mem _ (complementaryHorizontal hh hf k)
  have hb : u.1 = z.1 := projectionBase hh hf z
  have he : (z.1, u.2) = u := Prod.ext hb.symm rfl
  have hu' : Horizontal (g p) (z.1, u.2) := by
    rw [he]
    exact hu
  have hex : ∃ v : V, Horizontal (g p) (z.1, v) := ⟨u.2, hu'⟩
  have hl : Horizontal (g p) (z.1, liftCoefficient g z.1 p) := by
    unfold liftCoefficient
    rw [dite_eq_left hex]
    exact hex.choose_spec
  refine ⟨hl, ?_⟩
  change (z.1, liftCoefficient g z.1 p) = u
  rw [uniqueLift hh hp hl hu', he]

private def projectedField (h : B × V → B × V → B × V → ℂ)
    (A : B × V → B × V) (q : B × V) : B × V :=
  ((A q).1, liftCoefficient h (A q).1 q)

/-- The variable-coefficient bracket calculation of Example 4.16.
    Projecting an arbitrary smooth field generates the horizontal fields,
    since uniqueness fixes every field already horizontal. In any vertical
    direction the holomorphic part of the resulting mixed bracket stays
    in the horizontal space. -/
private theorem projectedDefect {Ω : B × V → B × V → B × V → ℝ}
    (hK : ∀ᶠ q in 𝓝 p, ClosedOneOneAt Ω q ∧ VerticalPositive (pairing Ω q))
    (hN : ∀ᶠ q in 𝓝 p, NilFrameAt (pairing Ω) F q)
    (A : B × V → B × V) (hA : ContDiffAt ℝ ∞ A p) :
    ContDiffAt ℝ ∞ (projectedField (pairing Ω) A) p ∧
    ∀ w : V, Horizontal (pairing Ω p)
      (defect (projectedField (pairing Ω) A) p (0, w)) := by
  have ht := hK.self_of_nhds.1
  have hf := hN.self_of_nhds
  let Y : Fin n → B × V → B × V := fun k => F (.inr k)
  let a : Fin n → B × V → ℂ := fun k q => pairing Ω q (A q) (Y k q)
  let H := horizontalSpace ht.herm
  have he : projectedField (pairing Ω) A =ᶠ[𝓝 p]
      (fun q => ∑ k : Fin n, a k q • Y k q) := by
    filter_upwards [hK, hN] with q hq hFq
    exact (projectionFormula hq.1.herm hq.2 hFq (A q)).2
  have hy (k : Fin n) : ContDiffAt ℝ ∞ (Y k) p := hf.smooth (.inr k)
  have ha (k : Fin n) : ContDiffAt ℝ ∞ (a k) p :=
    ht.smooth A (Y k) hA (hy k)
  have hm (k : Fin n) : Y k p ∈ H := complementaryHorizontal ht.herm hf k
  have hc (w : V) (k : Fin n) :
      fderiv ℝ (Y k) p (I • ((0 : B), w)) = I • fderiv ℝ (Y k) p (0, w) := by
    have hspan : Submodule.span ℂ (Set.range fun j : Fin m => F (.inl j) p) ≤
        complexDirections (fderiv ℝ (Y k) p) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact mixedCR ((hf.smooth (.inl j)).differentiableAt (by simp))
        ((hy k).differentiableAt (by simp)) (hf.brackets j (.inr k))
    exact hspan (hf.spanVertical w)
  have hsum (w : V) := sumDefect (p := p) (w := ((0 : B), w))
    Finset.univ H a Y ha hy hm (hc w)
  have hd := ((hsum 0).1.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq he
  refine ⟨(hsum 0).1.congr_of_eventuallyEq he, ?_⟩
  intro w
  change defect (projectedField (pairing Ω) A) p (0, w) ∈ H
  unfold defect
  rw [hd.fderiv]
  exact (hsum w).2

/-- The vanishing vertical Cauchy–Riemann defect makes the real fiber
    derivative into a continuous complex-linear derivative. -/
private theorem fiberHolomorphic {Γ : B × V → V}
    (hs : DifferentiableAt ℝ Γ p)
    (hc : ∀ w : V, fderiv ℝ Γ p (I • ((0 : B), w)) =
      I • fderiv ℝ Γ p (0, w)) :
    DifferentiableAt ℂ (fun z => Γ (p.1, z)) p.2 := by
  let inclV : V →L[ℝ] (B × V) :=
    (0 : V →L[ℝ] B).prod (ContinuousLinearMap.id ℝ V)
  let D : V →L[ℝ] V := (fderiv ℝ Γ p).comp inclV
  have hI (w : V) : D (I • w) = I • D w := by
    change fderiv ℝ Γ p ((0 : B), I • w) = I • fderiv ℝ Γ p (0, w)
    have hw := hc w
    change fderiv ℝ Γ p (I • (0 : B), I • w) = I • fderiv ℝ Γ p (0, w) at hw
    rw [smul_zero] at hw
    exact hw
  let L : V →L[ℂ] V :=
    { toFun := fun v => D v
      map_add' := fun x y => map_add D x y
      map_smul' := fun a v => mapComplexScalar D (hI v) a
      cont := D.continuous }
  have hi : HasFDerivAt (fun z : V => (p.1, z)) inclV p.2 :=
    (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk
      (ContinuousLinearMap.id ℝ V).hasFDerivAt
  have hr : HasFDerivAt (fun z : V => Γ (p.1, z)) D p.2 :=
    hs.hasFDerivAt.comp p.2 hi
  -- Both scalar fields give the same normed little-o remainder because
  -- the underlying functions of D and L agree definitionally.
  have hl : HasFDerivAt (fun z : V => Γ (p.1, z)) L p.2 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hr ⊢
    exact hr
  exact hl.differentiableAt

private theorem localLift {Ω : B × V → B × V → B × V → ℝ}
    (hK : ∀ᶠ q in 𝓝 p, ClosedOneOneAt Ω q ∧ VerticalPositive (pairing Ω q))
    (hN : ∀ᶠ q in 𝓝 p, NilFrameAt (pairing Ω) F q)
    (b : B) : HolomorphicLiftAt (pairing Ω) p b := by
  obtain ⟨ht, hv⟩ := hK.self_of_nhds
  have hf := hN.self_of_nhds
  let Γ := liftCoefficient (pairing Ω) b
  let H := horizontalSpace ht.herm
  have hProj := projectedDefect hK hN (fun _ => (b, (0 : V)))
    (by apply contDiffAt_const)
  have hΓ : ContDiffAt ℝ ∞ Γ p := hProj.1.snd
  have hdΓ : DifferentiableAt ℝ Γ p := hΓ.differentiableAt (by simp)
  have hcr (w : V) : fderiv ℝ Γ p (I • ((0 : B), w)) =
      I • fderiv ℝ Γ p (0, w) := by
    have hmem : defect (fun q => (b, Γ q)) p (0, w) ∈ H := hProj.2 w
    -- The base coefficient of this lift is fixed. Its derivative defect
    -- is therefore vertical as well as horizontal, hence zero.
    have hd := (hasFDerivAt_const (𝕜 := ℝ) b p).prodMk hdΓ.hasFDerivAt
    unfold defect at hmem
    rw [hd.fderiv] at hmem
    change ((0 : B) - I • (0 : B),
      fderiv ℝ Γ p (I • ((0 : B), w)) - I • fderiv ℝ Γ p (0, w)) ∈ H at hmem
    rw [smul_zero, sub_zero] at hmem
    apply sub_eq_zero.mp
    exact verticalZero hv hmem
  have hol := fiberHolomorphic hdΓ hcr
  unfold HolomorphicLiftAt
  refine ⟨?_, hΓ, hol, ?_⟩
  · have hl := (projectionFormula ht.herm hv hf (b, 0)).1
    intro v
    constructor
    · exact fun h => uniqueLift ht.herm hv h hl
    · intro h
      rw [h]
      exact hl
  · intro w
    exact (MixedBracket.projected_eq_dbar hdΓ b (0, w)).symm.trans
      (MixedBracket.projected_vertical_eq_zero hdΓ hol b w)

section Fibrations

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
  [ChartedSpace (B × V) X] [ChartedSpace B S]

/-- Holomorphic coordinates in which the given map is projection. -/
def ProjectionChart (f : X → S) (e : OpenPartialHomeomorph X (B × V))
    (d : OpenPartialHomeomorph S B) : Prop :=
  HolomorphicChart e ∧ HolomorphicChart d ∧
    ∀ x ∈ e.source, f x ∈ d.source ∧ (e x).1 = d (f x)

structure RelativelyKahlerFibration (f : X → S)
    (ωX : TangentForm (B × V) X) : Prop where
  cover : ∀ x : X, ∃ (e : OpenPartialHomeomorph X (B × V))
      (d : OpenPartialHomeomorph S B), x ∈ e.source ∧ ProjectionChart f e d
  total : ∀ (e : OpenPartialHomeomorph X (B × V)) (d : OpenPartialHomeomorph S B),
    ProjectionChart f e d → ∀ p ∈ e.target,
      ClosedOneOneAt (chartForm ωX e) p ∧ VerticalPositive (pairing (chartForm ωX e) p)

/-- Rollenske–Tomassini–Wang, Def. 5.4 (p. 849) requires Def. 3.5
    (p. 838) for the fiber foliation with the same Hermitian metric.
    Def. 3.5 specifies local unitary frames with these two bracket
    identities. In projection coordinates the first block is vertical.
    Orthogonality of the second block follows as proved above.
    Properness and the horizontal isometry to the base are not needed.
    Local fields may be extended by zero outside their neighborhood. -/
def HasNilpotentFiberFoliation (f : X → S) (ωX : TangentForm (B × V) X) : Prop :=
  ∀ (e : OpenPartialHomeomorph X (B × V)) (d : OpenPartialHomeomorph S B),
    ProjectionChart f e d → ∀ p ∈ e.target,
      ∃ (m n : ℕ) (F : (Fin m ⊕ Fin n) → B × V → B × V),
        ∀ᶠ q in 𝓝 p, q ∈ e.target ∧ NilFrameAt (pairing (chartForm ωX e)) F q

/-- In the coordinates of eq. rel_kah_lift the orthogonal lift
    b ↦ (b, Γ(b)) gives a complex-linear splitting. -/
def LinearSplittingAt (g : B × V → B × V → B × V → ℂ) (p : B × V) : Prop :=
  ∃ L : B →ₗ[ℂ] B × V, ∀ b : B,
    L b = (b, liftCoefficient g b p) ∧ Horizontal (g p) (L b)

private theorem splittingAt {p : B × V} {g : B × V → B × V → B × V → ℂ}
    {m n : ℕ} {F : (Fin m ⊕ Fin n) → B × V → B × V}
    (hh : HermitianPairing (g p)) (hp : VerticalPositive (g p))
    (hf : NilFrameAt g F p) : LinearSplittingAt g p := by
  let L := (frameProjection hh (fun k : Fin n => F (.inr k) p)).comp
    (LinearMap.inl ℂ B V)
  refine ⟨L, fun b => ?_⟩
  have hb : L b = (b, liftCoefficient g b p) :=
    (projectionFormula hh hp hf (b, 0)).2.symm
  refine ⟨hb, ?_⟩
  rw [hb]
  exact (projectionFormula hh hp hf (b, 0)).1

/-- Relative holomorphicity of the connection induced by the two-form,
    expressed in every holomorphic projection chart. -/
def RelativelyHolomorphic (f : X → S) (ωX : TangentForm (B × V) X) : Prop :=
  ∀ (e : OpenPartialHomeomorph X (B × V)) (d : OpenPartialHomeomorph S B),
    ProjectionChart f e d → ∀ p ∈ e.target,
      LinearSplittingAt (pairing (chartForm ωX e)) p ∧ ∀ b : B,
      HolomorphicLiftAt (pairing (chartForm ωX e)) p b

/-- Li–Sheng, Example 4.16. The orthogonal connection of a relatively
    Kähler complex nilpotent fibration is relatively holomorphic. -/
theorem omegaRelativelyHolomorphic
    [IsManifold 𝓘(ℂ,B × V) ∞ X] [IsManifold 𝓘(ℂ,B) ∞ S]
    (f : X → S) (ωX : TangentForm (B × V) X)
    (hK : RelativelyKahlerFibration (B := B) (V := V) f ωX)
    (hN : HasNilpotentFiberFoliation (B := B) (V := V) f ωX) :
    RelativelyHolomorphic (B := B) (V := V) f ωX := by
  intro e d he p hp
  obtain ⟨m, n, F, hF⟩ := hN e d he p hp
  obtain ⟨ht, hv⟩ := hK.total e d he p hp
  refine ⟨splittingAt ht.herm hv hF.self_of_nhds.2, fun b => ?_⟩
  refine localLift (Ω := chartForm ωX e) (p := p) (F := F) ?_ ?_ b
  · exact hF.mono fun q hq => hK.total e d he q hq.1
  · exact hF.mono fun _ hq => hq.2

end Fibrations
end Splitting
end NzLean.RelativelyKahlerFibrations.Example416
end

noncomputable section

open scoped Manifold ContDiff Topology
open Filter

namespace NzLean.RelativelyKahlerFibrations.Example416

/- Rollenske, Tomassini and Wang, Ann. Mat. Pura Appl. 199 (2020),
   DOI 10.1007/s10231-019-00903-3. Definition 3.5 is on p. 838 and
   Definition 5.4, including equation (5.4), is on p. 849.

   Li–Sheng, Introduction, source line 254:
   "A holomorphic fibration $f: X\to S$ is a holomorphic submersion
   between complex manifolds $X$ and $S$."
   We use the local projection formulation of submersion. This convention
   imposes no additional global surjectivity requirement. -/

section Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- A smooth positive Hermitian pairing in every holomorphic chart.
No closedness condition is placed on the base metric. -/
def HermitianMetric (Ω : TangentForm E M) : Prop :=
  ∀ e : OpenPartialHomeomorph M E, HolomorphicChart e → ∀ p ∈ e.target,
    HermitianPairing (pairing (chartForm Ω e) p) ∧
    (∀ u : E, u ≠ 0 → 0 < (pairing (chartForm Ω e) p u u).re) ∧
    (∀ U W : E → E, ContDiffAt ℝ ∞ U p → ContDiffAt ℝ ∞ W p →
      ContDiffAt ℝ ∞ (fun q => pairing (chartForm Ω e) q (U q) (W q)) p)
end Metric

variable {B V : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
  [ChartedSpace (B × V) X] [ChartedSpace B S]

/-- RTW Definition 3.5 in holomorphic projection coordinates. The
(1,0) representation of a real tangent vector is used throughout.
The two complex spans therefore encode the two real distributions with
their conjugates. The last condition is the pair of complex brackets
expanded into the four real identities in CNCSBrackets. -/
structure RTWFrameAt {m n : ℕ} (g : B × V → B × V → B × V → ℂ)
    (F : (Fin m ⊕ Fin n) → B × V → B × V) (p : B × V) : Prop where
  smooth : ∀ i, ContDiffAt ℝ ∞ (F i) p
  unitary : ∀ i j, g p (F i p) (F j p) = if i = j then 1 else 0
  frame : ∀ u : B × V, u ∈ Submodule.span ℂ (Set.range fun i => F i p)
  fiber : ∀ u : B × V, u.1 = 0 ↔
    u ∈ Submodule.span ℂ (Set.range fun j : Fin m => F (.inl j) p)
  orthogonal : ∀ u : B × V, Horizontal (g p) u ↔
    u ∈ Submodule.span ℂ (Set.range fun k : Fin n => F (.inr k) p)
  commute : ∀ (j : Fin m) (k : Fin m ⊕ Fin n), CNCSBrackets (F (.inl j)) (F k) p

omit [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V] in
theorem RTWFrameAt.toNilFrameAt {m n : ℕ} {g : B × V → B × V → B × V → ℂ}
    {F : (Fin m ⊕ Fin n) → B × V → B × V} {p : B × V}
    (h : RTWFrameAt g F p) : NilFrameAt g F p where
  smooth := h.smooth
  orthonormal := h.unitary
  spanAll := h.frame
  vertical j := (h.fiber _).mpr (Submodule.subset_span ⟨j, rfl⟩)
  spanVertical w := (h.fiber (0, w)).mp rfl
  brackets := h.commute

/-- RTW Definition 5.4. Properness is written using compact inverse images.
For a projection chart the tangent map sends u to u.1, giving (5.4)
in the final field. The fiber foliation is measured with ωX itself. -/
structure ComplexNilpotentFibration (f : X → S) (ωX : TangentForm (B × V) X)
    (ωS : TangentForm B S) : Prop where
  totalMetric : HermitianMetric ωX
  baseMetric : HermitianMetric ωS
  proper : Continuous f ∧ ∀ C : Set S, IsCompact C → IsCompact (f ⁻¹' C)
  submersion : ∀ x : X, ∃ (e : OpenPartialHomeomorph X (B × V))
    (d : OpenPartialHomeomorph S B), x ∈ e.source ∧ ProjectionChart f e d
  fiberFoliation : ∀ (e : OpenPartialHomeomorph X (B × V))
    (d : OpenPartialHomeomorph S B), ProjectionChart f e d → ∀ p ∈ e.target,
      ∃ (m n : ℕ) (F : (Fin m ⊕ Fin n) → B × V → B × V),
        ∀ᶠ q in 𝓝 p, q ∈ e.target ∧ RTWFrameAt (pairing (chartForm ωX e)) F q
  horizontalIsometry : ∀ (e : OpenPartialHomeomorph X (B × V))
    (d : OpenPartialHomeomorph S B), ProjectionChart f e d → ∀ p ∈ e.target,
      ∀ u v : B × V, Horizontal (pairing (chartForm ωX e) p) u →
        Horizontal (pairing (chartForm ωX e) p) v →
        pairing (chartForm ωX e) p u v = pairing (chartForm ωS d) p.1 u.1 v.1

/-- Only the foliation part of Definition 5.4 is needed by the local theorem. -/
theorem ComplexNilpotentFibration.toFiberFoliation
    {f : X → S} {ωX : TangentForm (B × V) X} {ωS : TangentForm B S}
    (h : ComplexNilpotentFibration f ωX ωS) : HasNilpotentFiberFoliation f ωX := by
  intro e d he p hp
  obtain ⟨m, n, F, hF⟩ := h.fiberFoliation e d he p hp
  exact ⟨m, n, F, hF.mono fun _ hq => ⟨hq.1, hq.2.toNilFrameAt⟩⟩

/-- Li–Sheng, Example 4.16, with both original hypotheses. -/
theorem omegaRelativelyHolomorphicOfComplexNilpotentFibration
    [IsManifold 𝓘(ℂ,B × V) ∞ X] [IsManifold 𝓘(ℂ,B) ∞ S]
    (f : X → S) (ωX : TangentForm (B × V) X) (ωS : TangentForm B S)
    (hK : RelativelyKahlerFibration f ωX) (hN : ComplexNilpotentFibration f ωX ωS) :
    RelativelyHolomorphic f ωX :=
  omegaRelativelyHolomorphic f ωX hK hN.toFiberFoliation

end NzLean.RelativelyKahlerFibrations.Example416
end
