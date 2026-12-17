import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import ComplexFiberBundle.Geometry.AssociatedBundles.FiniteEvaluationsForVerticalFields

noncomputable section

open Filter
open scoped Topology ContDiff Classical
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields

namespace NzLean.HolomorphicConnections.HolomorphicLiftZeroMixedCurvature

/- Li–Sheng, arXiv:2602.13838v3, §3, Extension classes, proof of
   Corollary 3.8 near line 1246. We prove the mixed-curvature vanishing
   step directly in associated product charts. Complex tangent spaces
   represent the (1,0) tangent bundles. The principal cocycle, associated
   fibers, vertical tangent coordinates and finite evaluations are those
   of FiniteEvaluationsForVerticalFields. -/

section Calculus

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

def RealSmoothAt (f : U → V) (x : U) : Prop :=
  letI : NormedSpace ℝ U := NormedSpace.restrictScalars ℝ ℂ U
  letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  ContDiffAt ℝ ∞ f x

private theorem smooth_of_complex {f : U → V} {x : U}
    (h : ContDiffAt ℂ ∞ f x) : RealSmoothAt f x := by
  let _ : NormedSpace ℝ U := NormedSpace.restrictScalars ℝ ℂ U
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  let _ : IsScalarTower ℝ ℂ U := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let _ : IsScalarTower ℝ ℂ V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  change ContDiffAt ℝ ∞ f x
  exact h.restrict_scalars ℝ

/-- The complex-antilinear part of the real Fréchet differential. -/
def barPartial (f : U → V) (x w : U) : V :=
  letI : NormedSpace ℝ U := NormedSpace.restrictScalars ℝ ℂ U
  letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  let d := fderiv ℝ f x
  (2 : ℂ)⁻¹ • (d w + Complex.I • d (Complex.I • w))

private theorem barPartial_zero {f : U → V} {x : U}
    (h : ContDiffAt ℂ ∞ f x) (w : U) : barPartial f x w = 0 := by
  let _ : NormedSpace ℝ U := NormedSpace.restrictScalars ℝ ℂ U
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  let _ : IsScalarTower ℝ ℂ U := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let _ : IsScalarTower ℝ ℂ V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hc : DifferentiableAt ℂ f x := h.differentiableAt (by simp)
  have hd : HasFDerivAt f ((fderiv ℂ f x).restrictScalars ℝ) x :=
    hc.hasFDerivAt.restrictScalars ℝ
  change (2 : ℂ)⁻¹ • (fderiv ℝ f x w +
    Complex.I • fderiv ℝ f x (Complex.I • w)) = 0
  rw [hd.fderiv]
  change (2 : ℂ)⁻¹ • (fderiv ℂ f x w +
    Complex.I • fderiv ℂ f x (Complex.I • w)) = 0
  rw [map_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
    add_neg_cancel, smul_zero]

end Calculus

section BaseCoordinates

variable (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
  {S : Type*} [TopologicalSpace S] [ChartedSpace B S]

def baseChange (b c s : S) : B →L[ℂ] B :=
  fderiv ℂ (fun z : B => chartAt B c ((chartAt B b).symm z)) (chartAt B b s)

private theorem baseChange_center (s : S) :
    baseChange B s s s = ContinuousLinearMap.id ℂ B :=
  frame_self B s

end BaseCoordinates

section Slices

variable {B E S Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace E Y]

private theorem fiberSlice {A : S → Y → E} {s : S}
    (h : JointHol B E A s) : A s ∈ holFields E Y := by
  intro a
  have hp : ContDiffAt ℂ ∞ (fun z : E => (origin B s, z)) (origin E a) :=
    contDiffAt_const.prodMk contDiffAt_id
  have hs : (chartAt B s).symm (origin B s) = s := back_origin B s
  simpa only [Function.comp_def, hs] using (h a).comp (origin E a) hp

private theorem baseSlice {A : S → Y → E} {s : S}
    (h : JointHol B E A s) (y : Y) :
    ContDiffAt ℂ ∞ (fun z => A ((chartAt B s).symm z) y) (origin B s) := by
  have hp : ContDiffAt ℂ ∞ (fun z : B => (z, origin E y)) (origin B s) :=
    contDiffAt_id.prodMk contDiffAt_const
  simpa only [Function.comp_def, atFrame_origin] using (h y).comp (origin B s) hp

end Slices

variable {B H S G ι : Type*}
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [TopologicalSpace S] [ChartedSpace B S]
  [Group G] [TopologicalSpace G] [ChartedSpace H G]
  (P : Principal B H S G ι)

def InPatch (i : ι) (b s : S) : Prop :=
  s ∈ P.dom i ∧ s ∈ (chartAt B b).source

/-- The inverse associated chart has precisely the prescribed fiber label.
    This uses the equivalence constructed from the principal cocycle. -/
theorem fiberChart_label {Y : Type*} [MulAction G Y] {s : S}
    (i : P.Index s) (y : Y) : ((P.fiberChart Y i).symm y).val i = y :=
  (P.fiberChart Y i).apply_symm_apply y

section Bundle

variable (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction G Y]

/-- The full derivative of (t,y) ↦ (t,gᵢⱼ(t) • y), including the
    derivative of the transition function in the base direction. -/
def tangentChange (s : S) (i j : P.Index s) (y : Y) :
    (B × E) →L[ℂ] (B × E) :=
  fderiv ℂ (fun p : B × E =>
    (p.1, chartAt E (P.g i.val j.val s • y)
      (P.g i.val j.val ((chartAt B s).symm p.1) • (chartAt E y).symm p.2)))
    (origin B s, origin E y)

/-- Tangent vectors of the associated total space in all product charts. -/
def totalTangent (s : S) (x : P.Fiber Y s) :
    Submodule ℂ (B × (P.Index s → E)) where
  carrier := {u | ∀ i j : P.Index s, (u.1, u.2 i) =
    tangentChange P E Y s i j (x.val j) (u.1, u.2 j)}
  zero_mem' := by
    intro i j
    exact (map_zero (tangentChange P E Y s i j (x.val j))).symm
  add_mem' := by
    intro u v hu hv i j
    change (u.1, u.2 i) + (v.1, v.2 i) =
      tangentChange P E Y s i j (x.val j) ((u.1, u.2 j) + (v.1, v.2 j))
    rw [map_add, hu i j, hv i j]
  smul_mem' := by
    intro c u hu i j
    change c • (u.1, u.2 i) =
      tangentChange P E Y s i j (x.val j) (c • (u.1, u.2 j))
    rw [map_smul, hu i j]

/-- The differential of the projection in associated product coordinates. -/
def df (s : S) (x : P.Fiber Y s) : ↥(totalTangent P E Y s x) →ₗ[ℂ] B where
  toFun u := u.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure Splitting where
  lift : ∀ (s : S) (x : P.Fiber Y s), B →ₗ[ℂ] ↥(totalTangent P E Y s x)
  project : ∀ (s : S) (x : P.Fiber Y s) (v : B), df P E Y s x (lift s x v) = v

/-- Unfolding the direct image comparison’s vertical tangent spaces gives exactly the vertical
    Jacobian matching condition. The reverse implication constructs a
    vertical family from every family satisfying that condition. -/
theorem verticalFamily_coordinates {s : S} (V : P.Fiber Y s → P.Index s → E) :
    (∃ Z : P.verticalFamily E Y s, ∀ x, (Z x).val = V x) ↔
      ∀ (x : P.Fiber Y s) (i j : P.Index s),
        V x i = fderiv ℂ (fun z : E =>
          chartAt E (P.g i.val j.val s • x.val j)
            (P.g i.val j.val s • (chartAt E (x.val j)).symm z))
          (origin E (x.val j)) (V x j) := by
  constructor
  · rintro ⟨Z, hZ⟩ x i j
    rw [← hZ x]
    exact (Z x).property i j
  · intro h
    exact ⟨fun x => ⟨V x, h x⟩, fun _ => rfl⟩

/-- Holomorphic vertical fields on the whole associated fiber. -/
def fieldFiber (s : S) : Submodule ℂ (P.verticalFamily E Y s) where
  carrier := {Z | ∀ i : P.Index s, P.verticalCoord E Y s i Z ∈ holFields E Y}
  zero_mem' := by
    intro i
    rw [map_zero]
    exact (holFields E Y).zero_mem
  add_mem' := by
    intro Z W hZ hW i
    rw [map_add]
    exact (holFields E Y).add_mem (hZ i) (hW i)
  smul_mem' := by
    intro c Z hZ i
    rw [map_smul]
    exact (holFields E Y).smul_mem c (hZ i)

/-- Restrict an actual section of the imported vertical direct image to
    one whole fiber. Joint holomorphicity gives the required membership. -/
def directImageValue {U : Set S} (w : ↥((P.directImage E Y).obj U)) (t : U) :
    ↥(fieldFiber P E Y t.val) := by
  refine ⟨w.val t, ?_⟩
  intro i
  have hj : JointHol B E ((P.directImage E Y).read w.val i.val) t.val :=
    w.property i.val t.val t.property i.property
  have hm := fiberSlice hj
  rw [(P.directImage E Y).read_on w.val (i := i.val) t.property i.property] at hm
  exact hm

abbrev BaseOne := (s : S) → B →ₗ[ℂ] ↥(fieldFiber P E Y s)

/-- A (1,1)-tensor has a conjugate-linear second argument. -/
abbrev BaseMixed := (s : S) → B →ₗ[ℂ]
  (B →ₛₗ[starRingEnd ℂ] ↥(fieldFiber P E Y s))

def readField (i : ι) (s : S) (Z : ↥(fieldFiber P E Y s)) : Y → E :=
  if h : s ∈ P.dom i then P.verticalCoord E Y s ⟨i, h⟩ Z.val else 0

/-- Keep the base frame and associated trivialization fixed when
    differentiating a coefficient. -/
def readOne (A : BaseOne P E Y) (i : ι) (s : S) (v : B) (y : Y) (z : B) : E :=
  let t := (chartAt B s).symm z
  readField P E Y i t (A t (baseChange B s t t v)) y

def readMixed (F : BaseMixed P E Y) (i : ι) (s : S)
    (v w : B) (y : Y) (z : B) : E :=
  let t := (chartAt B s).symm z
  readField P E Y i t (F t (baseChange B s t t v) (baseChange B s t t w)) y

/- In finite rank the finite evaluations of `FiniteEvaluationsForVerticalFields` suffice to test
   smoothness of field-valued coefficients. We use all evaluations. -/
def SmoothOne (A : BaseOne P E Y) : Prop :=
  ∀ (s : S) (i : P.Index s) (v : B) (y : Y),
    RealSmoothAt (readOne P E Y A i.val s v y) (origin B s)

/-- Smooth forms satisfying the alternating Dolbeault closedness equation. -/
def ClosedMixed (F : BaseMixed P E Y) : Prop :=
  (∀ (s : S) (i : P.Index s) (v w : B) (y : Y),
    RealSmoothAt (readMixed P E Y F i.val s v w y) (origin B s)) ∧
  ∀ (s : S) (i : P.Index s) (v w u : B) (y : Y),
    barPartial (readMixed P E Y F i.val s v w y) (origin B s) u =
    barPartial (readMixed P E Y F i.val s v u y) (origin B s) w

abbrev Cycles := {F : BaseMixed P E Y // ClosedMixed P E Y F}

/-- Two cycles differ by the Dolbeault differential of a smooth global
    direct-image-valued (1,0)-form. The antiholomorphic differential
    is written first in the wedge product. -/
def Cohomologous (F K : Cycles P E Y) : Prop :=
  ∃ A : BaseOne P E Y, SmoothOne P E Y A ∧
    ∀ (s : S) (i : P.Index s) (v w : B) (y : Y),
      P.verticalCoord E Y s i (F.val s v w).val y -
        P.verticalCoord E Y s i (K.val s v w).val y =
      barPartial (readOne P E Y A i.val s v y) (origin B s) w

def Dolbeault11 := Quot (Cohomologous P E Y)

def dolbeaultClass (F : Cycles P E Y) : Dolbeault11 P E Y :=
  Quot.mk (Cohomologous P E Y) F

private theorem readField_zero (i : ι) (s : S) :
    readField P E Y i s 0 = 0 := by
  by_cases h : s ∈ P.dom i <;> simp [readField, h]

private theorem readMixed_zero (i : ι) (s : S) (v w : B) (y : Y) :
    readMixed P E Y 0 i s v w y = (fun _ : B => (0 : E)) := by
  funext z
  exact congrFun (readField_zero P E Y i ((chartAt B s).symm z)) y

def zeroCycle : Cycles P E Y := by
  refine ⟨0, ?_⟩
  constructor
  · intro s i v w y
    rw [readMixed_zero]
    exact smooth_of_complex contDiffAt_const
  · intro s i v w u y
    rw [readMixed_zero, readMixed_zero]
    have h : ContDiffAt ℂ ∞ (fun _ : B => (0 : E)) (origin B s) := contDiffAt_const
    exact (barPartial_zero h u).trans (barPartial_zero h w).symm

instance zeroDolbeault : Zero (Dolbeault11 P E Y) where
  zero := dolbeaultClass P E Y (zeroCycle P E Y)

end Bundle

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction G Y]

/-- Lift a fixed base-frame vector. The fiber tangent vector initially
    uses the preferred tangent coordinates at the fiber point. -/
def chartLift (L : Splitting P E Y) (i : ι) (b : S) (v : B)
    (t : S) (y : Y) : B × E :=
  if h : InPatch P i b t then
    let j : P.Index t := ⟨i, h.1⟩
    let x := (P.fiberChart Y j).symm y
    let u := (L.lift t x (baseChange B b t t v)).val
    (baseChange B t b t u.1, u.2 j)
  else 0

/-- The splitting identity determines the base component throughout
    the patch. The other component is the output of the same lift. -/
theorem chartLift_on (L : Splitting P E Y) (i : ι) (b : S) (v : B)
    (t : S) (ht : InPatch P i b t) (y : Y) :
    chartLift P L i b v t y =
      (baseChange B t b t (baseChange B b t t v),
        (L.lift t ((P.fiberChart Y (⟨i, ht.1⟩ : P.Index t)).symm y)
          (baseChange B b t t v)).val.2 ⟨i, ht.1⟩) := by
  unfold chartLift
  rw [dite_eq_left ht]
  apply Prod.ext
  · exact congrArg (fun u : B => baseChange B t b t u)
      (L.project t ((P.fiberChart Y (⟨i, ht.1⟩ : P.Index t)).symm y)
        (baseChange B b t t v))
  · rfl

def correction (L : Splitting P E Y) (i : ι) (b : S) (v : B)
    (t : S) (y : Y) : E := (chartLift P L i b v t y).2

/-- The full product-coordinate expression uses the derivative of the
    change from the moving fiber frame at y to the fixed chart at a.
    The derivative is evaluated at every chart argument. -/
def liftExpression (L : Splitting P E Y) (i : ι) (b : S) (v : B)
    (s : S) (a : Y) (p : B × E) : B × E :=
  let t := (chartAt B s).symm p.1
  let y := (chartAt E a).symm p.2
  let u := chartLift P L i b v t y
  (u.1, fderiv ℂ (fun z : E => chartAt E a ((chartAt E y).symm z))
    (origin E y) u.2)

/-- the direct image comparison’s atFrame is exactly this chart Jacobian applied to the field
    at the inverse chart point, as an equality on the entire coordinate
    domain. -/
theorem expression_in_frame (L : Splitting P E Y) (i : ι) (b : S) (v : B)
    (s : S) (a : Y) :
    liftExpression P L i b v s a =
      (fun p : B × E =>
        let t := (chartAt B s).symm p.1
        ((chartLift P L i b v t ((chartAt E a).symm p.2)).1,
          atFrame E a p.2 (correction P L i b v t))) := rfl

/-- Holomorphicity of the bundle map on fixed local base-frame vectors. -/
def Holomorphic (L : Splitting P E Y) : Prop :=
  ∀ (i : ι) (b : S) (v : B) (s : S), InPatch P i b s → ∀ a : Y,
    ContDiffAt ℂ ∞ (liftExpression P L i b v s a) (origin B s, origin E a)

/-- The full coordinate test is equivalent to the two component tests.
    In particular the vertical test is the joint holomorphicity used
    in the imported direct image. -/
theorem holomorphic_iff_in_charts (L : Splitting P E Y) :
    Holomorphic P L ↔
      ∀ (i : ι) (b : S) (v : B) (s : S), InPatch P i b s →
        (∀ a : Y, ContDiffAt ℂ ∞
          (fun p : B × E => (chartLift P L i b v
            ((chartAt B s).symm p.1) ((chartAt E a).symm p.2)).1)
          (origin B s, origin E a)) ∧
        JointHol B E (correction P L i b v) s := by
  constructor
  · intro h i b v s hs
    constructor
    · intro a
      have hp : ContDiff ℂ ∞ (fun q : B × E => q.1) :=
        (ContinuousLinearMap.fst ℂ B E).contDiff
      have hh := h i b v s hs a
      rw [expression_in_frame] at hh
      have hfst := hp.contDiffAt.comp (origin B s, origin E a) hh
      exact hfst
    · intro a
      have hp : ContDiff ℂ ∞ (fun q : B × E => q.2) :=
        (ContinuousLinearMap.snd ℂ B E).contDiff
      have hh := h i b v s hs a
      rw [expression_in_frame] at hh
      have hsnd := hp.contDiffAt.comp (origin B s, origin E a) hh
      exact hsnd
  · intro h i b v s hs a
    obtain ⟨hf, hv⟩ := h i b v s hs
    rw [expression_in_frame]
    exact (hf a).prodMk (hv a)

/-- Purity is supplied by the complex-linear splitting into the (1,0)
    tangent spaces. Relative holomorphicity requires the smooth lift to
    have holomorphic vertical coefficients on each whole fiber. -/
def RelativelyHolomorphicPure (D : Splitting P E Y) : Prop :=
  (∀ (i : ι) (s : S), s ∈ P.dom i → ∀ (v : B) (y : Y),
    chartLift P D i s v s y = (v, correction P D i s v s y)) ∧
  ∀ (i : ι) (b : S) (v : B) (s : S), InPatch P i b s →
    (∀ a : Y, RealSmoothAt (liftExpression P D i b v s a)
      (origin B s, origin E a)) ∧ correction P D i b v s ∈ holFields E Y

def HolomorphicFamilies (D : Splitting P E Y) : Prop :=
  ∀ (i : ι) (b : S) (v : B), ∃ Z : S → ↥(holFields E Y),
    (∀ t, (Z t).val = correction P D i b v t) ∧
    ∀ s, InPatch P i b s → VectorHol B Z s

/-- In [∂̄_w,L(∂_v)] the first coordinate field is fixed. Its bracket
    with the lift has vertical (1,0) coefficient equal to the conjugate
    derivative of the correction with the fiber point held fixed. -/
def mixedEntry (D : Splitting P E Y) (i : ι) (b s : S)
    (v w : B) (y : Y) : E :=
  barPartial (fun z : B => correction P D i b v ((chartAt B s).symm z) y)
    (origin B s) w

/-- The global mixed tensor is specified by its bracket coefficients
    in every associated product chart. -/
def RepresentsMixed (D : Splitting P E Y) (F : BaseMixed P E Y) : Prop :=
  ∀ (s : S) (i : P.Index s) (b : S), s ∈ (chartAt B b).source →
    ∀ (v w : B) (y : Y),
      P.verticalCoord E Y s i (F s (baseChange B b s s v) w).val y =
        mixedEntry P D i.val b s v w y

private theorem joint_correction (L : Splitting P E Y) (hL : Holomorphic P L)
    (i : ι) (b : S) (v : B) (s : S) (hs : InPatch P i b s) :
    JointHol B E (correction P L i b v) s :=
  ((holomorphic_iff_in_charts P L).mp hL i b v s hs).2

private theorem as_connection (L : Splitting P E Y) (hL : Holomorphic P L) :
    RelativelyHolomorphicPure P L := by
  constructor
  · intro i s hi v y
    apply Prod.ext
    · have hs : InPatch P i s s := ⟨hi, mem_chart_source B s⟩
      change (chartLift P L i s v s y).1 = v
      rw [chartLift_on P L i s v s hs y]
      simp only [baseChange_center, ContinuousLinearMap.id_apply]
    · rfl
  · intro i b v s hs
    exact ⟨fun a => smooth_of_complex (hL i b v s hs a),
      fiberSlice (joint_correction P L hL i b v s hs)⟩

private theorem component_zero (L : Splitting P E Y) (hL : Holomorphic P L)
    (i : ι) (b s : S) (hs : InPatch P i b s) (v w : B) (y : Y) :
    mixedEntry P L i b s v w y = 0 :=
  barPartial_zero (baseSlice (joint_correction P L hL i b v s hs) y) w

variable [FiniteDimensional ℂ B] [FiniteDimensional ℂ H] [FiniteDimensional ℂ E]
  [FiniteDimensional ℂ ↥(holFields E Y)]

/-- Identify the coefficient fibers with those of the associated
    holomorphic vector bundle in `FiniteEvaluationsForVerticalFields`. The isomorphisms commute with
    evaluation of actual direct-image sections under the direct image comparison’s section
    isomorphism. In particular all compatible holomorphic fields occur. -/
theorem coefficientIdentification (act : HolAction H E G Y) :
    ∃ ρ, ∃ e : (s : S) →
        (↥(fieldFiber P E Y s) ≃ₗ[ℂ] P.associatedFamily E Y ρ s),
      (∀ (s : S) (Z : ↥(fieldFiber P E Y s)) (i : P.Index s),
        ((e s Z).val i).val = P.verticalCoord E Y s i Z.val) ∧
      ∀ (U : Set S) (w : ↥((P.directImage E Y).obj U)),
        ∃ a : ↥((P.associatedSections E Y ρ).obj U), ∀ t : U,
          e t.val (directImageValue P E Y w t) = a.val t := by
  obtain ⟨_, _, _, _, ρ, hpush, _, _, _, _, Φ, hΦ⟩ :=
    holomorphicVerticalDirectImage P act
  let e (s : S) : ↥(fieldFiber P E Y s) ≃ₗ[ℂ] P.associatedFamily E Y ρ s := by
    let r (Z : ↥(fieldFiber P E Y s)) (i : P.Index s) : ↥(holFields E Y) :=
      ⟨P.verticalCoord E Y s i Z.val, Z.property i⟩
    have hr (Z : ↥(fieldFiber P E Y s)) : r Z ∈ P.associatedValue E Y ρ s := by
      intro i j
      apply Subtype.ext
      funext y
      obtain ⟨x, rfl⟩ := (P.fiberChart Y i).surjective y
      change P.verticalCoord E Y s i Z.val (x.val i) =
        (ρ (toEffective G Y (P.g i.val j.val s)) (r Z j)).val (x.val i)
      have hx : x.val i = P.g i.val j.val s • x.val j := x.property i j
      rw [P.verticalCoord_at E Y i Z.val x, hx, hpush]
      change (Z.val x).val i = actDeriv E (P.g i.val j.val s) (x.val j)
        (P.verticalCoord E Y s j Z.val (x.val j))
      rw [P.verticalCoord_at E Y j Z.val x]
      have hz := (verticalFamily_coordinates P E Y (s := s)
        (fun u => (Z.val u).val)).mp ⟨Z.val, fun _ => rfl⟩
      exact hz x i j
    let v (a : P.associatedFamily E Y ρ s) : P.verticalFamily E Y s := fun x =>
      ⟨fun i => (a.val i).val (x.val i), by
        intro i j
        change (a.val i).val (x.val i) =
          actDeriv E (P.g i.val j.val s) (x.val j) ((a.val j).val (x.val j))
        have hx : x.val i = P.g i.val j.val s • x.val j := x.property i j
        rw [a.property i j, hx]
        exact hpush (P.g i.val j.val s) (a.val j) (x.val j)⟩
    have hv (a : P.associatedFamily E Y ρ s) (i : P.Index s) :
        P.verticalCoord E Y s i (v a) = (a.val i).val := by
      funext y
      exact congrArg (a.val i).val (fiberChart_label P i y)
    have hmem (a : P.associatedFamily E Y ρ s) : v a ∈ fieldFiber P E Y s := by
      intro i
      rw [hv]
      exact (a.val i).property
    exact
      { toFun := fun Z => ⟨r Z, hr Z⟩
        invFun := fun a => ⟨v a, hmem a⟩
        map_add' := by
          intro Z W
          apply Subtype.ext
          funext i
          apply Subtype.ext
          exact map_add (P.verticalCoord E Y s i) Z.val W.val
        map_smul' := by
          intro c Z
          apply Subtype.ext
          funext i
          apply Subtype.ext
          exact map_smul (P.verticalCoord E Y s i) c Z.val
        left_inv := by
          intro Z
          apply Subtype.ext
          funext x
          apply Subtype.ext
          funext i
          exact P.verticalCoord_at E Y i Z.val x
        right_inv := by
          intro a
          apply Subtype.ext
          funext i
          apply Subtype.ext
          exact hv a i }
  have he (s : S) (Z : ↥(fieldFiber P E Y s)) (i : P.Index s) :
      ((e s Z).val i).val = P.verticalCoord E Y s i Z.val := rfl
  refine ⟨ρ, e, he, ?_⟩
  intro U w
  refine ⟨(Φ.iso U) w, ?_⟩
  intro t
  apply Subtype.ext
  funext i
  apply Subtype.ext
  have ha := congrFun (hΦ U w i.val) t.val
  change ((P.associatedSections E Y ρ).read ((Φ.iso U) w).val i.val t.val).val =
    (P.directImage E Y).read w.val i.val t.val at ha
  rw [(P.associatedSections E Y ρ).read_on ((Φ.iso U) w).val
      (i := i.val) t.property i.property,
    (P.directImage E Y).read_on w.val (i := i.val) t.property i.property] at ha
  exact (he t.val (directImageValue P E Y w t) i).trans ha.symm

/-- The finite point evaluations in `FiniteEvaluationsForVerticalFields` identify the jointly
    holomorphic correction with a holomorphic family in H⁰(Y,TY). -/
private theorem coefficient_families (act : HolAction H E G Y)
    (L : Splitting P E Y) (hL : Holomorphic P L) : HolomorphicFamilies P L := by
  obtain ⟨r, ⟨obs, hobs⟩, hcoord, _⟩ := holomorphicVerticalDirectImage P act
  intro i b v
  have hf (t : S) : correction P L i b v t ∈ holFields E Y := by
    by_cases ht : InPatch P i b t
    · exact fiberSlice (joint_correction P L hL i b v t ht)
    · have he : correction P L i b v t = 0 := by
        funext y
        simp [correction, chartLift, ht]
      rw [he]
      exact (holFields E Y).zero_mem
  let Z : S → ↥(holFields E Y) := fun t => ⟨correction P L i b v t, hf t⟩
  refine ⟨Z, fun _ => rfl, ?_⟩
  intro s hs
  apply (hcoord Z s).mpr
  apply contDiffAt_pi.mpr
  intro k
  have hx : ContDiffAt ℂ ∞
      (fun z : B => (Z ((chartAt B s).symm z)).val (r.point k)) (origin B s) :=
    baseSlice (joint_correction P L hL i b v s hs) (r.point k)
  let q : E →ₗ[ℂ] ℂ :=
    { toFun := fun e => obs k e
      map_add' := fun u v => map_add (obs k) u v
      map_smul' := fun c u => map_smul (obs k) c u }
  let q' : E →L[ℂ] ℂ := ⟨q, q.continuous_of_finiteDimensional⟩
  have hq : ContDiff ℂ ∞ (fun e : E => obs k e) := q'.contDiff
  simpa only [Function.comp_def, hobs] using hq.contDiffAt.comp (origin B s) hx

/-- The identified direct-image fibers are detected by their chart
    readings. Thus vanishing of all bracket coefficients forces global
    vanishing of the mixed tensor. -/
private theorem global_zero (act : HolAction H E G Y)
    (L : Splitting P E Y) (hL : Holomorphic P L)
    (F : BaseMixed P E Y) (hF : RepresentsMixed P L F) : F = 0 := by
  obtain ⟨ρ, e, he, _⟩ := coefficientIdentification P act
  funext s
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  change F s v w = 0
  apply (e s).injective
  rw [map_zero]
  apply Subtype.ext
  funext i
  apply Subtype.ext
  change ((e s (F s v w)).val i).val = (0 : Y → E)
  rw [he]
  funext y
  have hc := hF s i s (mem_chart_source B s) v w y
  rw [baseChange_center, ContinuousLinearMap.id_apply] at hc
  exact hc.trans (component_zero P L hL i.val s s
    ⟨i.property, mem_chart_source B s⟩ v w y)

/-- The given holomorphic splitting itself supplies the relatively
    holomorphic pure connection. Its mixed bracket components vanish in
    every chart. They determine a unique global mixed curvature tensor,
    which vanishes and represents the zero Dolbeault class on the base. -/
theorem holomorphicSplittingZeroMixed (act : HolAction H E G Y)
    (L : Splitting P E Y) (hL : Holomorphic P L) :
    ∃ D : {K : Splitting P E Y // RelativelyHolomorphicPure P K},
      D.val = L ∧ HolomorphicFamilies P D.val ∧
      (∀ (i : ι) (b s : S), InPatch P i b s → ∀ (v w : B) (y : Y),
        mixedEntry P D.val i b s v w y = 0) ∧
      ∃ F : Cycles P E Y, RepresentsMixed P D.val F.val ∧
        (∀ K : BaseMixed P E Y, RepresentsMixed P D.val K → K = F.val) ∧
        F.val = 0 ∧ dolbeaultClass P E Y F = 0 := by
  refine ⟨⟨L, as_connection P L hL⟩, rfl, coefficient_families P act L hL,
    component_zero P L hL, ?_⟩
  have hex : ∃ F : Cycles P E Y, RepresentsMixed P L F.val := by
    refine ⟨zeroCycle P E Y, ?_⟩
    intro s i b hb v w y
    have hz := component_zero P L hL i.val b s ⟨i.property, hb⟩ v w y
    exact (congrFun (map_zero (P.verticalCoord E Y s i)) y).trans hz.symm
  obtain ⟨F, hF⟩ := hex
  have hz : F.val = 0 := global_zero P act L hL F.val hF
  have he : F = zeroCycle P E Y := Subtype.ext hz
  refine ⟨F, hF, ?_, hz, ?_⟩
  · intro K hK
    exact (global_zero P act L hL K hK).trans hz.symm
  · exact congrArg (dolbeaultClass P E Y) he

end NzLean.HolomorphicConnections.HolomorphicLiftZeroMixedCurvature

end
