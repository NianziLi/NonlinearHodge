import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothVerticalAndBaseFrames
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

open TopologicalSpace
open scoped Manifold Topology ContDiff BigOperators ComplexConjugate

namespace ComplexFiberBundle.Geometry.ComplexBundles

open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open FrameAlgebra

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/-
Li–Sheng, arXiv:2602.13838v3, §2, Lemma 2.4, near line 434.
We construct the contraction used in the translation of bundle morphisms.
The conjugate base tangent uses the graph convention of the smooth frame
lemma. Its dual carries the conjugate cotangent coordinates. Smoothness
of tensor sections is tested in the induced dual and vertical frames,
and smoothness of morphisms is tested jointly in base and fiber coordinates.
-/

universe u v w z

namespace VerticalContraction

section ConjugateBase

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]

private theorem twiceConj (c : ℂ) : conj (conj c) = c := by
  apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im, neg_neg]

private theorem graph_smul (c : ℂ) (b : B) :
    c • vec b (Complex.I • b) =
      vec (conj c • b) (Complex.I • (conj c • b)) := by
  have hr (r : ℝ) (a : B) : (r : ℂ) • a = r • a := by
    change (algebraMap ℝ ℂ r) • a = r • a
    rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
  have hc : conj c • b = c.re • b - c.im • (Complex.I • b) := by
    calc
      conj c • b = (((conj c).re : ℂ) + ((conj c).im : ℂ) * Complex.I) • b :=
        congrArg (fun d : ℂ => d • b) (Complex.re_add_im (conj c)).symm
      _ = _ := by
        rw [Complex.conj_re, Complex.conj_im, add_smul, mul_smul, hr, hr,
          neg_smul, sub_eq_add_neg]
  let J : B →ₗ[ℝ] B :=
    (Complex.I • (LinearMap.id : B →ₗ[ℂ] B)).restrictScalars ℝ
  have sq : J (J b) = -b := by
    change Complex.I • Complex.I • b = -b
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [hc]
  change c • vec b (J b) =
    vec (c.re • b - c.im • J b) (J (c.re • b - c.im • J b))
  rw [map_sub, map_smul, map_smul, sq, smul_neg, sub_neg_eq_add] <;> rfl

variable (B)

/-- The conjugate tangent fiber in the project's complexification. -/
def baseFiber : Submodule ℂ (CVec B) where
  carrier := Set.range (fun b : B => vec b (Complex.I • b))
  zero_mem' := by
    refine ⟨0, ?_⟩
    change vec (0 : B) (Complex.I • (0 : B)) = 0
    rw [smul_zero] <;> rfl
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨a + b, ?_⟩
    change vec (a + b) (Complex.I • (a + b)) =
      vec a (Complex.I • a) + vec b (Complex.I • b)
    rw [smul_add] <;> rfl
  smul_mem' := by
    rintro c _ ⟨b, rfl⟩
    exact ⟨conj c • b, (graph_smul c b).symm⟩

variable {B}

def conjugateVector (b : B) : baseFiber B :=
  ⟨vec b (Complex.I • b), ⟨b, rfl⟩⟩

theorem conjugateVector_add (a b : B) :
    conjugateVector (a + b) = conjugateVector a + conjugateVector b := by
  apply Subtype.ext
  change vec (a + b) (Complex.I • (a + b)) =
    vec a (Complex.I • a) + vec b (Complex.I • b)
  rw [smul_add] <;> rfl

theorem smul_conjugateVector (c : ℂ) (b : B) :
    c • conjugateVector b = conjugateVector (conj c • b) :=
  Subtype.ext (graph_smul c b)

theorem conjugateVector_surjective :
    Function.Surjective (conjugateVector (B := B)) := by
  intro v
  have hv : v.val ∈ Set.range (fun b : B => vec b (Complex.I • b)) := v.property
  obtain ⟨b, hb⟩ := hv
  exact ⟨b, Subtype.ext hb⟩

/-- The conjugate covector acts by conjugating the original pairing. -/
def conjugateCovector (l : B →ₗ[ℂ] ℂ) : ↥(baseFiber B) →ₗ[ℂ] ℂ where
  toFun v := conj (l (vr v.val))
  map_add' v w := by
    change conj (l (vr v.val + vr w.val)) =
      conj (l (vr v.val)) + conj (l (vr w.val))
    rw [map_add, map_add]
  map_smul' c v := by
    obtain ⟨b, rfl⟩ := conjugateVector_surjective v
    change conj (l (vr ((c • conjugateVector b).val))) = c * conj (l b)
    rw [smul_conjugateVector]
    change conj (l (conj c • b)) = c * conj (l b)
    rw [map_smul, smul_eq_mul, map_mul, twiceConj]

theorem conjugateCovector_apply (l : B →ₗ[ℂ] ℂ) (b : B) :
    conjugateCovector l (conjugateVector b) = conj (l b) := rfl

theorem conjugateCovector_add (l k : B →ₗ[ℂ] ℂ) :
    conjugateCovector (l + k) = conjugateCovector l + conjugateCovector k := by
  apply LinearMap.ext
  intro v
  change conj (l (vr v.val) + k (vr v.val)) =
    conj (l (vr v.val)) + conj (k (vr v.val))
  rw [map_add]

theorem conjugateCovector_smul (c : ℂ) (l : B →ₗ[ℂ] ℂ) :
    conjugateCovector (c • l) = conj c • conjugateCovector l := by
  apply LinearMap.ext
  intro v
  change conj (c * l (vr v.val)) = conj c * conj (l (vr v.val))
  rw [map_mul]

private def fromDual (g : ↥(baseFiber B) →ₗ[ℂ] ℂ) : B →ₗ[ℂ] ℂ where
  toFun b := conj (g (conjugateVector b))
  map_add' a b := by simp only [conjugateVector_add, map_add]
  map_smul' c b := by
    have he : conjugateVector (c • b) = conj c • conjugateVector b := by
      rw [smul_conjugateVector, twiceConj]
    change conj (g (conjugateVector (c • b))) = c * conj (g (conjugateVector b))
    rw [he, map_smul, smul_eq_mul, map_mul, twiceConj]

/-- Thus the whole dual of the graph represents the conjugate cotangent
fiber. The conjugate of a dual frame pairs with the conjugate frame. -/
theorem conjugateCovector_bijective :
    Function.Bijective (conjugateCovector (B := B)) := by
  constructor
  · intro l k h
    apply LinearMap.ext
    intro b
    have e := congrArg (fun g : ↥(baseFiber B) →ₗ[ℂ] ℂ =>
      conj (g (conjugateVector b))) h
    change conj (conj (l b)) = conj (conj (k b)) at e
    simpa only [twiceConj] using e
  · intro g
    refine ⟨fromDual g, ?_⟩
    apply LinearMap.ext
    intro v
    obtain ⟨b, rfl⟩ := conjugateVector_surjective v
    exact twiceConj (g (conjugateVector b))

end ConjugateBase

section TensorCalculus

variable {A D : Type*} [AddCommGroup A] [Module ℂ A]
  [AddCommGroup D] [Module ℂ D]

private def rankOne (l : A →ₗ[ℂ] ℂ) : D →ₗ[ℂ] (A →ₗ[ℂ] D) where
  toFun v := l.smulRight v
  map_add' v w := by
    apply LinearMap.ext
    intro u
    exact smul_add (l u) v w
  map_smul' c v := by
    apply LinearMap.ext
    intro u
    exact smul_comm (l u) c v

private def rankMap : (A →ₗ[ℂ] ℂ) →ₗ[ℂ] D →ₗ[ℂ] (A →ₗ[ℂ] D) where
  toFun l := rankOne l
  map_add' l k := by
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro u
    exact add_smul (l u) (k u) v
  map_smul' c l := by
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro u
    exact mul_smul c (l u) v

/-- The linear extension of the rank-one contraction. -/
def contractTensor : TensorProduct ℂ (A →ₗ[ℂ] ℂ) D →ₗ[ℂ] (A →ₗ[ℂ] D) :=
  TensorProduct.lift rankMap

theorem contractTensor_tmul (l : A →ₗ[ℂ] ℂ) (v : D) (u : A) :
    contractTensor (TensorProduct.tmul ℂ l v) u = l u • v := by
  simp only [contractTensor, TensorProduct.lift.tmul] <;> rfl

/-- Evaluation against a base vector and a vertical dual vector gives
one coefficient of a covector-valued tensor. -/
def tensorComponent (u : A) (r : D →ₗ[ℂ] ℂ) :
    TensorProduct ℂ (A →ₗ[ℂ] ℂ) D →ₗ[ℂ] ℂ :=
  let b : (A →ₗ[ℂ] ℂ) →ₗ[ℂ] (D →ₗ[ℂ] ℂ) :=
    { toFun := fun l => l u • r
      map_add' := fun l k => add_smul (l u) (k u) r
      map_smul' := fun c l => mul_smul c (l u) r }
  TensorProduct.lift b

theorem tensorComponent_tmul (u : A) (r : D →ₗ[ℂ] ℂ)
    (l : A →ₗ[ℂ] ℂ) (v : D) :
    tensorComponent u r (TensorProduct.tmul ℂ l v) = l u * r v := by
  simp only [tensorComponent, TensorProduct.lift.tmul] <;> rfl

private theorem contractComponent (u : A) (r : D →ₗ[ℂ] ℂ)
    (t : TensorProduct ℂ (A →ₗ[ℂ] ℂ) D) :
    r (contractTensor t u) = tensorComponent u r t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul l v =>
      rw [contractTensor_tmul, tensorComponent_tmul]
      exact map_smul r (l u) v
  | add a b ha hb =>
      simp only [map_add, LinearMap.add_apply, ha, hb]

private theorem rowFormula {n : ℕ} (e : Fin n → A) (r : D →ₗ[ℂ] ℂ)
    (t : TensorProduct ℂ (A →ₗ[ℂ] ℂ) D) (z : Fin n → ℂ) :
    r (contractTensor t (frameMap e z)) =
      ∑ j, z j * tensorComponent (e j) r t := by
  change r (contractTensor t (∑ j, z j • e j)) = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [map_smul, map_smul, smul_eq_mul, contractComponent]

def homComponent (u : A) (r : D →ₗ[ℂ] ℂ) : (A →ₗ[ℂ] D) →ₗ[ℂ] ℂ where
  toFun f := r (f u)
  map_add' f g := map_add r (f u) (g u)
  map_smul' c f := map_smul r c (f u)

end TensorCalculus

section FrameCoordinates

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

def frameVectors (K : Submodule ℂ (CVec E)) (a : Fin n → CVec E)
    (ha : IsComplexFrame (K : Set (CVec E)) a) (i : Fin n) : K :=
  ⟨a i, ha.1 i⟩

/-- The coefficient isomorphism associated to a project complex frame. -/
def frameEquiv (K : Submodule ℂ (CVec E)) (a : Fin n → CVec E)
    (ha : IsComplexFrame (K : Set (CVec E)) a) : (Fin n → ℂ) ≃ₗ[ℂ] ↥K := by
  let e := frameVectors K a ha
  have hv (t : Fin n → ℂ) : K.subtype (frameMap e t) = frameMap a t := by
    change K.subtype (∑ i, t i • e i) = ∑ i, t i • a i
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact map_smul K.subtype (t i) (e i)
  refine LinearEquiv.ofBijective (frameMap e) ⟨?_, ?_⟩
  · intro s t h
    apply ha.2.1
    exact (hv s).symm.trans ((congrArg K.subtype h).trans (hv t))
  · intro v
    have h : v.val ∈ Set.range (frameMap a) := by
      rw [ha.2.2]
      exact v.property
    obtain ⟨t, ht⟩ := h
    refine ⟨t, ?_⟩
    apply Subtype.ext
    exact (hv t).trans ht

end FrameCoordinates

private theorem smoothConstMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} {x : E} (c : ℂ) (h : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun t => c * g t) x :=
  (show ContDiffAt ℝ ∞ (fun _ : E => c) x from contDiffAt_const).mul h

/-- A row with smooth complex entries acts smoothly on the varying input
vector, with real smoothness in all variables. -/
private theorem smoothRow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (a : Fin n → E → ℂ) (x : E) (z : Fin n → ℂ)
    (ha : ∀ j, ContDiffAt ℝ ∞ (a j) x) :
    ContDiffAt ℝ ∞ (fun p : E × (Fin n → ℂ) => ∑ j, p.2 j * a j p.1) (x, z) := by
  have hf : ContDiffAt ℝ ∞ (fun p : E × (Fin n → ℂ) => p.1) (x, z) :=
    (ContinuousLinearMap.fst ℝ E (Fin n → ℂ)).contDiff.contDiffAt
  have ht (j : Fin n) : ContDiffAt ℝ ∞
      (fun p : E × (Fin n → ℂ) => p.2 j * a j p.1) (x, z) := by
    let ev : (E × (Fin n → ℂ)) →L[ℝ] ℂ :=
      { toFun := fun p => p.2 j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := (show Continuous (fun v : Fin n → ℂ => v j) from
          continuous_apply j).comp
          (show Continuous (Prod.snd : E × (Fin n → ℂ) → (Fin n → ℂ)) from
            continuous_snd) }
    have he : ContDiffAt ℝ ∞ (fun p : E × (Fin n → ℂ) => p.2 j) (x, z) :=
      ev.contDiff.contDiffAt
    exact he.mul ((ha j).comp (x, z) hf)
  have hs (s : Finset (Fin n)) : ContDiffAt ℝ ∞
      (fun p : E × (Fin n → ℂ) => ∑ j ∈ s, p.2 j * a j p.1) (x, z) := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact contDiffAt_const
    | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact (ht j).add ih
  exact hs Finset.univ

end VerticalContraction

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

namespace VerticalContraction

/-- Simultaneous smooth frames of the relative holomorphic tangent and
pulled-back conjugate tangent on an open subset of the total space. -/
structure LocalFramePair (P : ComplexFiberBundleOver B V X S Y) (m n : ℕ) where
  domain : Set X
  isOpen_domain : IsOpen domain
  k : Fin m → (y : X) → ComplexTangent B V y
  e : Fin n → X → CVec B
  smoothK : ∀ y ∈ domain, ∀ i, SmoothComplexAt B V (k i) y
  basisK : ∀ y ∈ domain,
    IsComplexFrame (P.T10 y : Set (ComplexTangent B V y)) (fun i => k i y)
  smoothE : ∀ y ∈ domain, ∀ j, SmoothBaseAt B V P.f (e j) y
  basisE : ∀ y ∈ domain,
    IsComplexFrame (baseFiber B : Set (CVec B)) (fun j => e j y)

theorem frames_cover (P : ComplexFiberBundleOver B V X S Y) (x : X) :
    ∃ (m n : ℕ) (p : LocalFramePair P m n), x ∈ p.domain := by
  obtain ⟨U, m, n, k, e, _lift, ho, hx, h⟩ := existsSmoothVerticalAndBaseFrames P x
  let p : LocalFramePair P m n :=
    { domain := U
      isOpen_domain := ho
      k := k
      e := e
      smoothK := fun y hy => (h y hy).1
      basisK := fun y hy => (h y hy).2.1
      smoothE := fun y hy => (h y hy).2.2.1
      basisE := fun y hy => (h y hy).2.2.2.1 }
  exact ⟨m, n, p, hx⟩

/-- The first tensor factor uses the conjugate cotangent identification
proved above. The vertical factor is the actual relative tangent fiber. -/
abbrev TensorAt (P : ComplexFiberBundleOver B V X S Y) (x : X) :=
  TensorProduct ℂ (↥(baseFiber B) →ₗ[ℂ] ℂ) ↥(P.T10 x)

abbrev HomAt (P : ComplexFiberBundleOver B V X S Y) (x : X) :=
  ↥(baseFiber B) →ₗ[ℂ] ↥(P.T10 x)

abbrev TensorField (P : ComplexFiberBundleOver B V X S Y) :=
  (x : X) → TensorAt P x

abbrev HomField (P : ComplexFiberBundleOver B V X S Y) :=
  (x : X) → HomAt P x

namespace LocalFramePair

variable {P : ComplexFiberBundleOver B V X S Y} {m n : ℕ}

def baseColumn (p : LocalFramePair P m n) (y : X) (hy : y ∈ p.domain) :
    Fin n → ↥(baseFiber B) :=
  frameVectors (baseFiber B) (fun j => p.e j y) (p.basisE y hy)

def baseIso (p : LocalFramePair P m n) (y : X) (hy : y ∈ p.domain) :
    (Fin n → ℂ) ≃ₗ[ℂ] ↥(baseFiber B) :=
  frameEquiv (baseFiber B) (fun j => p.e j y) (p.basisE y hy)

def verticalIso (p : LocalFramePair P m n) (y : X) (hy : y ∈ p.domain) :
    (Fin m → ℂ) ≃ₗ[ℂ] ↥(P.T10 y) :=
  frameEquiv (P.T10 y) (fun i => p.k i y) (p.basisK y hy)

def verticalRow (p : LocalFramePair P m n) (y : X) (hy : y ∈ p.domain)
    (i : Fin m) : ↥(P.T10 y) →ₗ[ℂ] ℂ :=
  (LinearMap.proj i : (Fin m → ℂ) →ₗ[ℂ] ℂ).comp
    (p.verticalIso y hy).symm.toLinearMap

/-- The tensor coefficient in the induced frame. Values off the open patch
are extended by zero to give representatives of the coordinate germs. -/
def tensorRead (p : LocalFramePair P m n) (i : Fin m) (j : Fin n) (y : X) :
    TensorField P →ₗ[ℂ] ℂ := by
  classical
  exact
    if hy : y ∈ p.domain then
      (tensorComponent (p.baseColumn y hy j) (p.verticalRow y hy i)).comp
        (LinearMap.proj y : TensorField P →ₗ[ℂ] TensorAt P y)
    else 0

/-- The output coordinate of a morphism at a vector with coordinates z. -/
def homRead (p : LocalFramePair P m n) (i : Fin m) (y : X) (z : Fin n → ℂ) :
    HomField P →ₗ[ℂ] ℂ := by
  classical
  exact
    if hy : y ∈ p.domain then
      (homComponent (p.baseIso y hy z) (p.verticalRow y hy i)).comp
        (LinearMap.proj y : HomField P →ₗ[ℂ] HomAt P y)
    else 0

end LocalFramePair

/-- Fiberwise contraction is defined before choosing any local frames. -/
def contractField (P : ComplexFiberBundleOver B V X S Y) :
    TensorField P →ₗ[ℂ] HomField P where
  toFun a x := contractTensor (a x)
  map_add' a b := by
    funext x
    exact map_add (contractTensor : TensorAt P x →ₗ[ℂ] HomAt P x) (a x) (b x)
  map_smul' c a := by
    funext x
    exact map_smul (contractTensor : TensorAt P x →ₗ[ℂ] HomAt P x) c (a x)

/-- The same intrinsic contraction has the matrix evaluation formula in
every frame pair. In particular the local formulas agree on overlaps. -/
theorem contract_in_frame {P : ComplexFiberBundleOver B V X S Y} {m n : ℕ}
    (p : LocalFramePair P m n) (i : Fin m) (y : X) (z : Fin n → ℂ)
    (a : TensorField P) :
    p.homRead i y z (contractField P a) = ∑ j, z j * p.tensorRead i j y a := by
  classical
  by_cases hy : y ∈ p.domain
  · simp only [LocalFramePair.homRead, LocalFramePair.tensorRead, dif_pos hy]
    exact rowFormula (p.baseColumn y hy) (p.verticalRow y hy i) (a y) z
  · simp only [LocalFramePair.homRead, LocalFramePair.tensorRead, dif_neg hy,
      LinearMap.zero_apply, mul_zero, Finset.sum_const_zero]

/-- Smooth sections of the conjugate cotangent tensor the vertical tangent.
The scalar coefficients are tested in every induced smooth tensor frame,
using the preferred total-space chart at the point of the test. -/
def smoothTensors (P : ComplexFiberBundleOver B V X S Y) :
    Submodule ℂ (TensorField P) where
  carrier := {a | ∀ (m n : ℕ) (p : LocalFramePair P m n) (x : X), x ∈ p.domain →
    ∀ (i : Fin m) (j : Fin n),
      ContDiffAt ℝ ∞
        (fun t : B × V => p.tensorRead i j ((chartAt (B × V) x).symm t) a)
        (chartAt (B × V) x x)}
  zero_mem' := by
    intro m n p x _hx i j
    simp only [map_zero]
    exact contDiffAt_const
  add_mem' := by
    intro a b ha hb m n p x hx i j
    simp only [map_add]
    exact (ha m n p x hx i j).add (hb m n p x hx i j)
  smul_mem' := by
    intro c a ha m n p x hx i j
    simp only [map_smul, smul_eq_mul]
    exact smoothConstMul c (ha m n p x hx i j)

/-- Smooth complex-linear bundle morphisms over the identity of X. In
local trivializations the base component is the identity. Each vertical
output coordinate must be smooth jointly in the base and input vector. -/
def smoothMorphisms (P : ComplexFiberBundleOver B V X S Y) :
    Submodule ℂ (HomField P) where
  carrier := {D | ∀ (m n : ℕ) (p : LocalFramePair P m n) (x : X), x ∈ p.domain →
    ∀ (i : Fin m) (z : Fin n → ℂ),
      ContDiffAt ℝ ∞
        (fun t : (B × V) × (Fin n → ℂ) =>
          p.homRead i ((chartAt (B × V) x).symm t.1) t.2 D)
        (chartAt (B × V) x x, z)}
  zero_mem' := by
    intro m n p x _hx i z
    simp only [map_zero]
    exact contDiffAt_const
  add_mem' := by
    intro a b ha hb m n p x hx i z
    simp only [map_add]
    exact (ha m n p x hx i z).add (hb m n p x hx i z)
  smul_mem' := by
    intro c a ha m n p x hx i z
    simp only [map_smul, smul_eq_mul]
    exact smoothConstMul c (ha m n p x hx i z)

theorem contractField_smooth {P : ComplexFiberBundleOver B V X S Y}
    (a : TensorField P) (ha : a ∈ smoothTensors P) :
    contractField P a ∈ smoothMorphisms P := by
  intro m n p x hx i z
  simp only [contract_in_frame]
  exact smoothRow
    (fun j t => p.tensorRead i j ((chartAt (B × V) x).symm t) a)
    (chartAt (B × V) x x) z (fun j => ha m n p x hx i j)

/-- The sharp operation on smooth sections. -/
def sharp (P : ComplexFiberBundleOver B V X S Y) :
    ↥(smoothTensors P) →ₗ[ℂ] ↥(smoothMorphisms P) :=
  ((contractField P).comp (smoothTensors P).subtype).codRestrict
    (smoothMorphisms P) (fun a => contractField_smooth (P := P) a.val a.property)

end VerticalContraction

open VerticalContraction

/-- Smooth complex-linear contraction for the vertical-valued forms of
Lemma 2.4. The fiber equation specifies the map on every tensor. The
pure tensor equation records the conjugate pairing convention, and the
last conclusion gives the local expression around every point. -/
theorem smoothLinearVerticalContraction (P : ComplexFiberBundleOver B V X S Y) :
    ∃ L : ↥(smoothTensors P) →ₗ[ℂ] ↥(smoothMorphisms P),
      (∀ (a : smoothTensors P) (x : X), (L a).val x = contractTensor (a.val x)) ∧
      (∀ a : smoothTensors P, contractField P a.val ∈ smoothMorphisms P) ∧
      L 0 = 0 ∧
      (∀ (a b : smoothTensors P) (c d : ℂ),
        L (c • a + d • b) = c • L a + d • L b) ∧
      (∀ (x : X) (l : B →ₗ[ℂ] ℂ) (k : P.T10 x) (b : B),
        contractTensor (TensorProduct.tmul ℂ (conjugateCovector l) k)
          (conjugateVector b) = conj (l b) • k) ∧
      ∀ x : X, ∃ (m n : ℕ) (p : LocalFramePair P m n), x ∈ p.domain ∧
        ∀ (a : smoothTensors P) (y : X), y ∈ p.domain →
          ∀ (i : Fin m) (z : Fin n → ℂ),
            p.homRead i y z (L a).val = ∑ j, z j * p.tensorRead i j y a.val := by
  refine ⟨sharp P, ?_, ?_, map_zero (sharp P), ?_, ?_, ?_⟩
  · intro a x
    rfl
  · intro a
    exact contractField_smooth (P := P) a.val a.property
  · intro a b c d
    rw [map_add, map_smul, map_smul]
  · intro x l k b
    exact contractTensor_tmul (conjugateCovector l) k (conjugateVector b)
  · intro x
    obtain ⟨m, n, p, hx⟩ := frames_cover P x
    refine ⟨m, n, p, hx, ?_⟩
    intro a y _hy i z
    exact contract_in_frame p i y z a.val

end ComplexFiberBundle.Geometry.ComplexBundles

end