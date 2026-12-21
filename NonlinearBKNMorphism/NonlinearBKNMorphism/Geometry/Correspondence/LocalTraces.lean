import NonlinearBKNMorphism.Geometry.Correspondence.TraceContinuity
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Regularity of the graph degree

All continuity assumptions concern tensors on the original bundles.
The graph chart may be any pointwise unitary chart, even a discontinuous
one. The derivative of the map comes from its given manifold smoothness.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

open MeasureTheory Coupling Transgression

open LocalMetric Bundle

section Forms

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {M : Type*} [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ,D) 1 M]

/-- Joint continuity on the fiber product of two copies of the tangent bundle. -/
def ContinuousForm (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    {M : Type*} [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ,D) 1 M]
    (A : (z : M) → TangentSpace 𝓘(ℝ,D) z →ₗ[ℝ] TangentSpace 𝓘(ℝ,D) z →ₗ[ℝ] ℝ) : Prop :=
  Continuous (fun p : TotalSpace (D × D)
    ((fun z : M => TangentSpace 𝓘(ℝ,D) z) ×ᵇ (fun z : M => TangentSpace 𝓘(ℝ,D) z)) =>
      A p.1 p.2.1 p.2.2)

theorem ContinuousForm.eval
    {A : (z : M) → TangentSpace 𝓘(ℝ,D) z →ₗ[ℝ] TangentSpace 𝓘(ℝ,D) z →ₗ[ℝ] ℝ}
    (h : ContinuousForm D A) {R : Type*} [TopologicalSpace R] {p : R → M}
    {v w : (y : R) → TangentSpace 𝓘(ℝ,D) (p y)} {x : R}
    (hv : ContinuousAt (fun y => (⟨p y,v y⟩ : TangentBundle 𝓘(ℝ,D) M)) x)
    (hw : ContinuousAt (fun y => (⟨p y,w y⟩ : TangentBundle 𝓘(ℝ,D) M)) x) :
    ContinuousAt (fun y => A (p y) (v y) (w y)) x := by
  let t := fun z : M => TangentSpace 𝓘(ℝ,D) z
  let f := fun y => (⟨p y, v y, w y⟩ : TotalSpace (D × D) (t ×ᵇ t))
  have hc : ContinuousAt f x :=
    (FiberBundle.Prod.isInducing_diag D t D t).continuousAt_iff.mpr (hv.prodMk hw)
  exact (show Continuous _ from h).continuousAt.comp hc

end Forms

def Hermitian.realPart {A : Type*} [AddCommGroup A] [Module ℝ A] {J : A →ₗ[ℝ] A}
    (g : Hermitian A J) : A →ₗ[ℝ] A →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => (g.form v w).re)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

def Horizontal.verticalMap (H : Horizontal P) (x : X) :
    RealT B V x →ₗ[ℝ] verticalSpace B V P.f x :=
  (LinearMap.id - (H.lift x).comp (bundleD (B := B) (V := V) P.f x)).codRestrict
    _ (fun a => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, map_sub, H.base, sub_self])

theorem Horizontal.verticalMap_apply (H : Horizontal P) (x : X) (a : RealT B V x) :
    (H.verticalMap x a).val = a - H.lift x (bundleD (B := B) (V := V) P.f x a) := rfl

/-- Regularity of the complex structure, the vertical projection of
the connection, the field pulled back to the total space, and the
ambient two-form. -/
structure ContinuousData (I : TotalJ P) (θ : HiggsTensor P) (H : Horizontal P)
    (Ω : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ) : Prop where
  complex : Continuous (fun p : TangentBundle 𝓘(ℝ,B × V) X =>
    (⟨p.1, I.J p.1 p.2⟩ : TangentBundle 𝓘(ℝ,B × V) X))
  vertical : Continuous (fun p : TangentBundle 𝓘(ℝ,B × V) X =>
    (⟨p.1, (H.verticalMap p.1 p.2).val⟩ : TangentBundle 𝓘(ℝ,B × V) X))
  field : Continuous (fun p : TangentBundle 𝓘(ℝ,B × V) X =>
    (⟨p.1, (θ.theta p.1 (bundleD (B := B) (V := V) P.f p.1 p.2)).val⟩ :
      TangentBundle 𝓘(ℝ,B × V) X))
  form : ContinuousForm (B × V) Ω

variable {I : TotalJ P} {K : TotalJ Q} {θ : HiggsTensor P} {η : HiggsTensor Q}
    {H : Horizontal P} {G : Horizontal Q} {metric : GraphMetric P Q I}
    {ω₁ : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    {ω₂ : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ}
    {ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ}

theorem ContinuousData.hermitian (h : ContinuousData I θ H ω₁)
    {m : (x : X) → Hermitian _ (P.J x)}
    (res : ∀ x (a b : verticalSpace B V P.f x), ω₁ x a.val b.val = ((m x).form a b).im)
    {R : Type*} [TopologicalSpace R] {p : R → X} {x : R}
    {a b : (y : R) → verticalSpace B V P.f (p y)}
    (ha : ContinuousAt (fun y => (⟨p y,(a y).val⟩ : TangentBundle 𝓘(ℝ,B × V) X)) x)
    (hb : ContinuousAt (fun y => (⟨p y,(b y).val⟩ : TangentBundle 𝓘(ℝ,B × V) X)) x) :
    ContinuousAt (fun y => (m (p y)).form (a y) (b y)) x := by
  have hj : ContinuousAt (fun y =>
      (⟨p y,(P.J (p y) (b y)).val⟩ : TangentBundle 𝓘(ℝ,B × V) X)) x := by
    simp only [← I.vertical]
    exact h.complex.continuousAt.comp hb
  have hre := h.form.eval ha hj
  have him := h.form.eval ha hb
  simp only [res, (m _).linear_I, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at hre him
  exact (((Complex.continuous_ofReal.continuousAt.comp hre).add
    ((Complex.continuous_ofReal.continuousAt.comp him).mul
      (continuousAt_const (y := Complex.I)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => (Complex.re_add_im _).symm))

namespace GraphChart

variable {F : SmoothMorphism P Q} {E : X → Type*} {n : ℕ}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    (C : GraphChart F I E n) (h : C.IsUnitaryFor metric)
    (g : ContinuousForm (B × V) (fun y => (metric.source y).realPart))

local notation "TX" => TangentBundle 𝓘(ℝ,B × V) X
local notation "TZ" => TangentBundle 𝓘(ℝ,B × W) Z

include h g in
/-- Real contraction in a pointwise unitary frame. A local basis comes
from the tangent bundle trivialization at each individual point. -/
theorem continuous_diagonal (A : (y : X) → RealT B V y →ₗ[ℝ] RealT B V y →ₗ[ℝ] ℝ)
    (hj : ∀ y v, A y (I.J y v) (I.J y v) = A y v v)
    (hc : ∀ x (a b : (y : X) → RealT B V y),
      ContinuousAt (fun y => (⟨y,a y⟩ : TX)) x → ContinuousAt (fun y => (⟨y,b y⟩ : TX)) x →
      ContinuousAt (fun y => A y (a y) (b y)) x) :
    Continuous (fun y => ∑ i, A y (C.frame y i) (C.frame y i)) := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨b,hb⟩ := exists_basis (B × V) (fun y : X => RealT B V y) x
  let m := fun y => (metric.source y).realPart
  have hu (y : X) (v : RealT B V y) : ∑ j, m y v (C.realFrame y j) • C.realFrame y j = v := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (C.real_expansion h y v)
    change ((metric.source y).form v _).re • _ = _
    rw [(metric.source y).symm v]
    simp
  have ht := continuousAt_trace m b (fun y => (metric.source y).pos)
    (x := x) (fun i j => g.eval (p := id) (hb i) (hb j)) C.realFrame hu A
      (fun i j => hc x _ _ (hb i) (hb j))
  simp only [Fintype.sum_sum_type, realFrame, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, hj] at ht
  refine (ht.div_const 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  ring

variable (r : ContinuousData I θ H ω₁) (s : ContinuousData K η G ω₂)
    (res : ∀ x (a b : verticalSpace B V P.f x),
      ω₁ x a.val b.val = ((metric.first x).form a b).im)
    (res' : ∀ z (a b : verticalSpace B W Q.f z),
      ω₂ z a.val b.val = ((metric.second z).form a b).im)

/-- The graph of the differential on the vertical part of the source. -/
def tangentLift (H : Horizontal P) (y : X) : RealT B V y →ₗ[ℝ] E y :=
  (C.identify y).toLinearMap.comp
    ((H.verticalMap y).prod ((F.dv y).comp (H.verticalMap y)))

theorem tangentLift_mem (H : Horizontal P) (y : X) (v : RealT B V y) :
    C.tangentLift H y v ∈ C.tangent y := by
  apply (C.image y (H.verticalMap y v, F.dv y (H.verticalMap y v))).mpr
  rw [LinearMap.mem_graph_iff]

theorem tangentLift_onto (H : Horizontal P) (y : X) (z : E y) (hz : z ∈ C.tangent y) :
    ∃ v, C.tangentLift H y v = z ∧ H.lift y (bundleD (B := B) (V := V) P.f y v) = 0 := by
  obtain ⟨⟨v,w⟩,rfl⟩ := (C.identify y).surjective z
  have he := (C.image y _).mp hz
  rw [LinearMap.mem_graph_iff] at he
  change w = F.dv y v at he
  have hv : bundleD (B := B) (V := V) P.f y v.val = 0 := v.property
  have hv' : H.verticalMap y v.val = v := Subtype.ext (by
    rw [Horizontal.verticalMap_apply, hv, map_zero, sub_zero])
  refine ⟨v.val, ?_, by rw [hv, map_zero]⟩
  change C.identify y (H.verticalMap y v.val, F.dv y (H.verticalMap y v.val)) = _
  rw [hv', he]

theorem tangentLift_ker (H : Horizontal P) (y : X) (v : RealT B V y)
    (hz : C.tangentLift H y v = 0)
    (hv : H.lift y (bundleD (B := B) (V := V) P.f y v) = 0) : v = 0 := by
  have he : (H.verticalMap y v, F.dv y (H.verticalMap y v)) = 0 :=
    (C.identify y).injective (hz.trans (map_zero (C.identify y)).symm)
  have e : (H.verticalMap y v).val = 0 := congrArg (fun z => z.1.val) he
  rwa [Horizontal.verticalMap_apply, hv, sub_zero] at e

private theorem map_continuous {x : X} {a : (y : X) → RealT B V y}
    (ha : ContinuousAt (fun y => (⟨y,a y⟩ : TX)) x) (F : SmoothMorphism P Q) :
    ContinuousAt (fun y => (⟨F.map y,F.d y (a y)⟩ : TZ)) x :=
  (F.smooth.continuous_tangentMap (by simp)).continuousAt.comp ha

include h r s res res' in
theorem continuous_test_pair {x : X} {a : (y : X) → RealT B V y}
    (ha : ContinuousAt (fun y => (⟨y,a y⟩ : TX)) x)
    {u : (y : X) → verticalSpace B V P.f y}
    {v : (y : X) → verticalSpace B W Q.f (F.map y)}
    (hu : ContinuousAt (fun y => (⟨y,(u y).val⟩ : TX)) x)
    (hv : ContinuousAt (fun y => (⟨F.map y,(v y).val⟩ : TZ)) x) :
    ContinuousAt (fun y => inner ℂ (C.tangentLift H y (a y))
      (C.identify y (u y,v y))) x := by
  have hw : ContinuousAt (fun y => (⟨y,(H.verticalMap y (a y)).val⟩ : TX)) x :=
    r.vertical.continuousAt.comp ha
  have hz := map_continuous hw F
  have h₁ := r.hermitian res (p := id) (a := fun y => H.verticalMap y (a y)) (b := u) hw hu
  have h₂ := s.hermitian res' (p := F.map) (a := fun y => F.dv y (H.verticalMap y (a y)))
    (b := v) hz hv
  simp only [tangentLift, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.prod_apply,
    Function.prod, h.isometric]
  exact h₁.add h₂

include h r s res res' in
theorem continuous_test_graph {x : X} {a b : (y : X) → RealT B V y}
    (ha : ContinuousAt (fun y => (⟨y,a y⟩ : TX)) x)
    (hb : ContinuousAt (fun y => (⟨y,b y⟩ : TX)) x) :
    ContinuousAt (fun y => realDot _ (C.tangentLift H y (a y))
      (C.tangentLift H y (b y))) x := by
  have hw : ContinuousAt (fun y => (⟨y,(H.verticalMap y (b y)).val⟩ : TX)) x :=
    r.vertical.continuousAt.comp hb
  have e := C.continuous_test_pair h r s res res' ha
    (u := fun y => H.verticalMap y (b y)) (v := fun y => F.dv y (H.verticalMap y (b y)))
    hw (map_continuous hw F)
  exact Complex.continuous_re.continuousAt.comp e

include g r in
private theorem continuous_lifts {x : X} {a b : (y : X) → RealT B V y}
    (ha : ContinuousAt (fun y => (⟨y,a y⟩ : TX)) x)
    (hb : ContinuousAt (fun y => (⟨y,b y⟩ : TX)) x) :
    ContinuousAt (fun y => (metric.source y).realPart
      (H.lift y (bundleD (B := B) (V := V) P.f y (a y)))
      (H.lift y (bundleD (B := B) (V := V) P.f y (b y)))) x := by
  have hv : ContinuousAt (fun y => (⟨y,(H.verticalMap y (a y)).val⟩ : TX)) x :=
    r.vertical.continuousAt.comp ha
  have hw : ContinuousAt (fun y => (⟨y,(H.verticalMap y (b y)).val⟩ : TX)) x :=
    r.vertical.continuousAt.comp hb
  have e := ((g.eval (p := id) ha hb).sub (g.eval (p := id) ha hw)).sub
    ((g.eval (p := id) hv hb).sub (g.eval (p := id) hv hw))
  refine e.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  simp only [Pi.sub_apply, id_eq, Horizontal.verticalMap_apply, map_sub, LinearMap.sub_apply]
  abel

variable [∀ y, (C.tangent y).HasOrthogonalProjection]

include h g r s res res' in
theorem continuous_projected {x : X} (u v : (y : X) → E y)
    (hu : ∀ a : (y : X) → RealT B V y, ContinuousAt (fun y => (⟨y,a y⟩ : TX)) x →
      ContinuousAt (fun y => inner ℂ (C.tangentLift H y (a y)) (u y)) x)
    (hv : ∀ a : (y : X) → RealT B V y, ContinuousAt (fun y => (⟨y,a y⟩ : TX)) x →
      ContinuousAt (fun y => inner ℂ (C.tangentLift H y (a y)) (v y)) x) :
    ContinuousAt (fun y => realDot _ ((C.tangent y).starProjection (u y))
      ((C.tangent y).starProjection (v y))) x := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  obtain ⟨b,hb⟩ := exists_basis (B × V) (fun y : X => RealT B V y) x
  exact continuousAt_projection b (fun y => (metric.source y).realPart)
    (fun y => (metric.source y).pos)
    (fun y => (H.lift y).comp (bundleD (B := B) (V := V) P.f y))
    (C.tangentLift H) C.tangent (C.tangentLift_ker H) (C.tangentLift_mem H)
    (C.tangentLift_onto H)
    (fun i j => continuous_lifts g r (hb i) (hb j))
    (fun i j => C.continuous_test_graph h r s res res' (hb i) (hb j))
    u v (fun i => Complex.continuous_re.continuousAt.comp (hu _ (hb i)))
    (fun i => Complex.continuous_re.continuousAt.comp (hv _ (hb i)))

section Tests
omit [∀ y, (C.tangent y).HasOrthogonalProjection]

/-- Test a vector-valued coefficient against vertical graph directions,
before applying orthogonal projection. -/
def ContinuousTests (H : Horizontal P) (L : (y : X) → RealT B V y →ₗ[ℝ] E y) : Prop :=
  ∀ (x : X) (a b : (y : X) → RealT B V y),
    ContinuousAt (fun y => (⟨y,a y⟩ : TX)) x → ContinuousAt (fun y => (⟨y,b y⟩ : TX)) x →
    ContinuousAt (fun y => inner ℂ (C.tangentLift H y (a y)) (L y (b y))) x

include h r s res res' in
theorem tests_differential : C.ContinuousTests H (C.differentialMap H G) := by
  intro x a b ha hb
  have e := C.continuous_test_pair h r s res res' ha
    (u := fun y => H.verticalMap y (b y))
    (v := fun y => G.verticalMap (F.map y) (F.d y (b y)))
    (r.vertical.continuousAt.comp hb) (s.vertical.continuousAt.comp (map_continuous hb F))
  refine e.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  have he : F.graphDu H G y (b y) =
      (H.verticalMap y (b y), G.verticalMap (F.map y) (F.d y (b y))) := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      rw [Horizontal.verticalMap_apply, F.d_over]
      rfl
  change inner ℂ _ (C.identify y (F.graphDu H G y (b y))) = _
  rw [he]

include h r s res res' in
theorem tests_t : C.ContinuousTests H (C.tMap θ η) := by
  intro x a b ha hb
  have e := C.continuous_test_pair h r s res res' ha
    (u := fun y => θ.theta y (bundleD (B := B) (V := V) P.f y (b y)))
    (v := fun y => η.theta (F.map y)
      (bundleD (B := B) (V := W) Q.f (F.map y) (F.d y (b y))))
    (r.field.continuousAt.comp hb) (s.field.continuousAt.comp (map_continuous hb F))
  simp only [F.d_over] at e
  exact e

include h r s res res' in
theorem tests_p : C.ContinuousTests H (C.pMap θ η H G) := by
  intro x a b ha hb
  have hu := C.tests_differential h r s res res' x a b ha hb
  have hv := C.tests_differential h r s res res' x a (fun y => I.J y (b y)) ha
    (r.complex.continuousAt.comp hb)
  have ht := C.tests_t h r s res res' x a b ha hb
  simp only [pMap, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, inner_add_right, inner_smul_right, inner_sub_right]
  exact (continuousAt_const.mul (hu.sub (continuousAt_const.mul hv))).add ht

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [FiniteDimensional ℝ W] [T2Space Z] [SecondCountableTopology Z] in
private theorem continuous_half_sum {R : Type*} [TopologicalSpace R] {p : R → Z}
    {a b : (y : R) → RealT B W (p y)} {x : R}
    (ha : ContinuousAt (fun y => (⟨p y,a y⟩ : TZ)) x)
    (hb : ContinuousAt (fun y => (⟨p y,b y⟩ : TZ)) x) :
    ContinuousAt (fun y => (⟨p y, (2 : ℝ)⁻¹ • (a y + b y)⟩ : TZ)) x := by
  rw [FiberBundle.continuousAt_totalSpace] at ha hb ⊢
  refine ⟨ha.1, ((continuousAt_const (y := (2 : ℝ)⁻¹)).smul
    (ha.2.add hb.2)).congr_of_eventuallyEq ?_⟩
  let e := trivializationAt (B × W) (fun z : Z => RealT B W z) (p x)
  have hp : ContinuousAt p x := ha.1
  have hx : p x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  filter_upwards [hp.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)] with y hy
  exact (map_smul (e.linearEquivAt ℝ (p y) hy) (2 : ℝ)⁻¹ (a y + b y)).trans
    (congrArg ((2 : ℝ)⁻¹ • ·) (map_add (e.linearEquivAt ℝ (p y) hy) (a y) (b y)))

include h r s res' in
theorem tests_q : C.ContinuousTests H (C.qMap K) := by
  intro x a b ha hb
  have hw : ContinuousAt (fun y => (⟨y,(H.verticalMap y (a y)).val⟩ : TX)) x :=
    r.vertical.continuousAt.comp ha
  have hu := map_continuous hb F
  have hv : ContinuousAt (fun y =>
      (⟨F.map y,K.J (F.map y) (F.d y (I.J y (b y)))⟩ : TZ)) x :=
    s.complex.continuousAt.comp (map_continuous
      (a := fun y => I.J y (b y)) (r.complex.continuousAt.comp hb) F)
  have e := s.hermitian res' (p := F.map) (a := fun y => F.dv y (H.verticalMap y (a y)))
    (b := fun y => F.dbar I K y (b y)) (map_continuous hw F) (continuous_half_sum hu hv)
  change ContinuousAt (fun y => inner ℂ (C.identify y
    (H.verticalMap y (a y), F.dv y (H.verticalMap y (a y))))
      (C.identify y (0, F.dbar I K y (b y)))) x
  simp only [h.isometric, map_zero, zero_add]
  exact e

include h r s res res' in
theorem tests_b : C.ContinuousTests H (C.bMap K H G) := by
  intro x a b ha hb
  have hu := C.tests_differential h r s res res' x a b ha hb
  have hv := C.tests_differential h r s res res' x a (fun y => I.J y (b y)) ha
    (r.complex.continuousAt.comp hb)
  have hq := C.tests_q h r s res' x a b ha hb
  simp only [bMap, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, inner_add_right, inner_smul_right, inner_sub_right]
  exact hq.sub (continuousAt_const.mul (hu.add (continuousAt_const.mul hv)))

end Tests

include h g r s res res' in
theorem continuous_mixed {L M : (y : X) → RealT B V y →ₗ[ℝ] E y}
    (hL : C.ContinuousTests H L) (hM : C.ContinuousTests H M)
    {x : X} {a b : (y : X) → RealT B V y}
    (ha : ContinuousAt (fun y => (⟨y,a y⟩ : TX)) x)
    (hb : ContinuousAt (fun y => (⟨y,b y⟩ : TX)) x) :
    ContinuousAt (fun y => C.mixedForm y (L y) (M y) (a y) (b y)) x :=
  C.continuous_projected h g r s res res' (fun y => L y (a y)) (fun y => M y (b y))
    (fun t ht => hL x t a ht ha) (fun t ht => hM x t b ht hb)

include h g r s res res' in
/-- The tangential correction in Definition 6.9 is continuous. The
calculation applies to all maps admitting a unitary graph chart. -/
theorem continuous_tangentialTrace :
    Continuous (C.tangentialTrace K θ η H G) := by
  have hp := C.tests_p h r s res res'
  have hq := C.tests_q h r s res'
  have ht := C.tests_t h r s res res'
  have hb := C.tests_b h r s res res'
  have d := C.continuous_diagonal h g (C.correctionForm K θ η H G)
    (fun y v => by rw [correctionForm_diag, correctionForm_diag, correction_rotate])
    (fun x a b ha hc =>
      ((C.continuous_mixed h g r s res res' hp hp ha hc).neg.add
        (C.continuous_mixed h g r s res res' hq hq ha hc)).add
      ((C.continuous_mixed h g r s res res' ht ht ha hc).sub
        (C.continuous_mixed h g r s res res' hb hb ha hc)))
  simp only [correctionForm_diag] at d
  exact d

include h g r s res res' in
/-- The integrand of Φ also uses only mixed projected pairings. -/
theorem continuous_anomaly :
    Continuous (Frame.anomaly (C.coeff K θ η H G) C.tangent) := by
  have hp := C.tests_p h r s res res'
  have hq := C.tests_q h r s res'
  have ht := C.tests_t h r s res res'
  have hb := C.tests_b h r s res res'
  have d := C.continuous_diagonal h g (C.anomalyForm K θ η H G)
    (C.anomalyForm_rotate K θ η H G)
    (fun x a b ha hc => (continuousAt_const (y := (4 : ℝ))).smul
      ((C.continuous_mixed h g r s res res' hp ht ha hc).add
        (C.continuous_mixed h g r s res res' hq hb ha hc)))
  simp only [anomalyForm_diag] at d
  exact d

omit [∀ y, (C.tangent y).HasOrthogonalProjection]

include h g r in
theorem continuous_firstTrace (ha : ∀ x, (ω₁ x).IsAlt) :
    Continuous (C.firstTrace ω₁) := by
  refine C.continuous_diagonal h g
    (fun y => (ω₁ y).compl₁₂ LinearMap.id (I.J y)) ?_ ?_
  · intro y v
    simp only [LinearMap.compl₁₂_apply, LinearMap.id_apply, I.square, map_neg]
    exact (ha y).neg _ _
  · intro x a b hu hv
    exact r.form.eval (p := id) (v := a) (w := fun y => I.J y (b y)) hu
      (r.complex.continuousAt.comp hv)

include h g r s in
theorem continuous_secondTrace (hd : ∀ z, (ω₂ z).IsAlt) :
    Continuous (C.secondTrace ω₂) := by
  refine C.continuous_diagonal h g
    (fun y => (ω₂ (F.map y)).compl₁₂ (F.d y) ((F.d y).comp (I.J y))) ?_ ?_
  · intro y v
    simp only [LinearMap.compl₁₂_apply, LinearMap.comp_apply, I.square, map_neg]
    exact (hd _).neg _ _
  · intro x a b hu hv
    exact s.form.eval (map_continuous hu F) (map_continuous (a := fun y => I.J y (b y))
      (r.complex.continuousAt.comp hv) F)

include h g r in
theorem continuous_basicTrace [IsManifold 𝓘(ℝ,B) 1 S]
    (hz : ∀ z, (ζ₁ z + ζ₂ z).IsAlt)
    (cz : ContinuousForm B (M := S) (fun z => ζ₁ z + ζ₂ z)) :
    Continuous (C.basicTrace ζ₁ ζ₂) := by
  let df := bundleD (B := B) (V := V) P.f
  refine C.continuous_diagonal h g
    (fun y => (ζ₁ (P.f y) + ζ₂ (P.f y)).compl₁₂ (df y) ((df y).comp (I.J y))) ?_ ?_
  · intro y v
    simp only [LinearMap.compl₁₂_apply, LinearMap.comp_apply, I.square, map_neg]
    exact (hz _).neg _ _
  · intro x a b hu hv
    have hd := P.smooth.continuous_tangentMap (by simp)
    exact cz.eval (p := P.f) (v := fun y => df y (a y)) (w := fun y => df y (I.J y (b y)))
      (hd.continuousAt.comp hu) (hd.continuousAt.comp (r.complex.continuousAt.comp hv))

end GraphChart

namespace SmoothMorphism

variable
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    {M : Z → Type*} [∀ z, LieRing (M z)] [∀ z, LieAlgebra ℂ (M z)] [∀ z, Module ℝ (M z)]
    (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)
    (d : FactorData I θ H metric.first (firstModel metric) ω₁ ζ₁ L)
    (e : FactorData K η G metric.second (secondModel metric) ω₂ ζ₂ M)
    (cm : ContinuousForm (B × V) (fun y => (metric.source y).realPart))
    (r : ContinuousData I θ H ω₁) (s : ContinuousData K η G ω₂)

include cm r s d e in
/-- The four continuity assertions in the degree argument follow from
regularity on the individual bundles and the base. -/
theorem regularTraces_of_continuous [IsManifold 𝓘(ℝ,B) 1 S]
    (hz : ∀ z, (ζ₁ z + ζ₂ z).IsAlt)
    (cz : ContinuousForm B (M := S) (fun z => ζ₁ z + ζ₂ z)) :
    F.RegularTraces hf K θ η H G metric ω₁ ω₂ ζ₁ ζ₂ := by
  let C := F.unitaryChart metric hf
  have h := F.unitaryChart_isUnitaryFor metric hf
  exact ⟨C.continuous_firstTrace h cm r d.alt, C.continuous_secondTrace h cm r s e.alt,
    C.continuous_basicTrace h cm r hz cz, C.continuous_tangentialTrace h cm r s d.res e.res⟩

include cm r s in
/-- When the basic corrections are zero no real manifold instance on the
base is needed for the continuity argument. -/
theorem regularTraces_zero
    (p : FactorData I θ H metric.first (firstModel metric) ω₁ 0 L)
    (q : FactorData K η G metric.second (secondModel metric) ω₂ 0 M) :
    F.RegularTraces hf K θ η H G metric ω₁ ω₂ 0 0 := by
  let C := F.unitaryChart metric hf
  have h := F.unitaryChart_isUnitaryFor metric hf
  refine ⟨C.continuous_firstTrace h cm r p.alt, C.continuous_secondTrace h cm r s q.alt,
    ?_, C.continuous_tangentialTrace h cm r s p.res q.res⟩
  refine continuous_const.congr (f := fun _ : X => (0 : ℝ)) fun x => ?_
  simp [GraphChart.basicTrace, GraphChart.basicSum]

variable [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]


variable [μ.IsOpenPosMeasure]
    {a : ℕ} (b : S → Module.Basis (Fin a) ℂ B)
    [MeasurableSpace S] [OpensMeasurableSpace S]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    {σ : Measure S} {da : Measure B} [Measure.IsAddHaarMeasure da]
    {atlas : Bochner.VolumeAtlas σ da} {g : Bochner.Balanced atlas a}
    {ν : (s : S) → Measure {x // P.f x = s}}
    [∀ s, (ν s).IsOpenPosMeasure] [∀ s, IsFiniteMeasureOnCompacts (ν s)]
    {N : Type*} [LieRing N] [LieAlgebra ℂ N] [Module ℝ N]

include cm r s d e in
/-- Theorem 1.12 with regularity imposed only on the original tensors.
Local transport data are used solely in the flat direction. -/
theorem continuous_factor_correspondence [IsManifold 𝓘(ℝ,B) 1 S]
    (hz : ∀ z, (ζ₁ z + ζ₂ z).IsAlt)
    (cz : ContinuousForm B (M := S) (fun z => ζ₁ z + ζ₂ z))
    (hn : 0 < sourceDim B V)
    (T : F.IsFlat H G → ∃ (β : Bochner.Primitive g)
      (t : BetaCharts V N (Module.finrank ℝ V / 2) ν
        (F.baseOperators K θ η H G metric hf b) β), t.Harmonic) :
    (F.IsFlat H G → F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ = 0 ∧
      F.IsHiggs I K θ η) ∧
    (F.IsHiggs I K θ η → 0 ≤ F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ ∧
      (F.IsFlat H G ↔ F.metricDegree K θ η H G metric hf ω₁ ω₂ ζ₁ ζ₂ μ = 0)) := by
  exact F.factor_correspondence hf d e μ b hn
    (fun _ => F.regularTraces_of_continuous hf d e cm r s hz cz) T

/-- The zero-correction bijection of Theorem 1.13 with no per-map
continuity or integrability hypotheses on the degree. -/
def continuousFactorDegreeZeroEquiv
    (cm : ContinuousForm (B × V) (fun y => (metric.source y).realPart))
    (r : ContinuousData I θ H ω₁) (s : ContinuousData K η G ω₂)
    (p : FactorData I θ H metric.first (firstModel metric) ω₁ 0 L)
    (q : FactorData K η G metric.second (secondModel metric) ω₂ 0 M)
    (hn : 0 < sourceDim B V)
    (T : ∀ f : SmoothMorphism P Q, ∀ h : f.FiberwiseHolomorphic, f.IsFlat H G →
      ∃ (β : Bochner.Primitive g) (t : BetaCharts V N (Module.finrank ℝ V / 2) ν
        (f.baseOperators K θ η H G metric h b) β), t.Harmonic) :
    {f : SmoothMorphism P Q // f.FiberwiseHolomorphic ∧ f.IsFlat H G} ≃
    {f : SmoothMorphism P Q // f.HiggsOfDegreeZero K θ η H G metric ω₁ ω₂ μ} :=
  factorDegreeZeroEquiv (metric := metric) μ b p q hn
    (fun f h => f.regularTraces_zero (f.fiberwise_of_pseudoholomorphic I K h.1) cm r s p q) T

end SmoothMorphism

end
end NonlinearBKNMorphism.Graphs
