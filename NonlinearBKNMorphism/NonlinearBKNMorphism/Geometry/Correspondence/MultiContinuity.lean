import NonlinearBKNMorphism.Geometry.Correspondence.MultiGeometry
import NonlinearBKNMorphism.Geometry.Correspondence.LocalTraces
import NonlinearBKNMorphism.Geometry.Correspondence.Section
import NonlinearBKNMorphism.Analysis.Bochner.MetricVolume

/-!
# Energy densities of lifts along holomorphic maps

The relative tangent space of a multisection is zero, including at
ramification points. Its normal energy is therefore the trace of the
ambient fiber metric on the four components. We compute the trace
in local real frames and allow arbitrary pointwise unitary coordinates.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    {I : TotalJ P}

namespace HolomorphicLift

variable {θ : HiggsTensor P} {H : Horizontal P}
    {m : (x : X) → Hermitian _ (P.J x)}
    {e : (x : X) → Hermitian.Model (m x) (firstDim P x)}
    {Ω : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    {ζ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    (F : HolomorphicLift I D T) (d : FactorData I θ H m e Ω ζ L)
    {n : ℕ}

local notation "J" => F.jet θ H e

open Graphs.LocalMetric

section Geometry

variable (res : ∀ x (v w : verticalSpace B V P.f x), Ω x v.val w.val = ((m x).form v w).im)

variable [IsManifold 𝓘(ℝ,D) ∞ T]

local notation "TT" => TangentBundle 𝓘(ℝ,D) T
local notation "TX" => TangentBundle 𝓘(ℝ,B × V) X

variable (f : T → Module.Basis (Fin n) ℂ D) (r : ContinuousData I θ H Ω)

omit [IsScalarTower ℝ ℂ D] in
private theorem derivative_continuous {x : T} {a : T → D}
    (ha : ContinuousAt (fun y => (⟨y,a y⟩ : TT)) x) :
    ContinuousAt (fun y => (⟨F.u y, F.du y (a y)⟩ : TX)) x :=
  (F.smooth.continuous_tangentMap (by simp)).continuousAt.comp ha

/-- The ambient vertical differential relative to the given connection. -/
private def vert (H : Horizontal P)
    (e : (x : X) → Hermitian.Model (m x) (firstDim P x)) (y : T) : D →ₗ[ℝ] F.Space y :=
  (e (F.u y)).toEuclidean.toLinearMap.comp (F.derivative H y)

omit [IsManifold 𝓘(ℝ,D) ∞ T] in
private theorem vert_apply (y : T) (v : D) :
    F.inclusion e y (F.vert H e y v) = (H.verticalMap (F.u y) (F.du y v)).val := by
  change F.inclusion _ _ ((e (F.u y)).toEuclidean (F.derivative H y v)) = _
  rw [F.iota_coord, F.derivative_val, Horizontal.verticalMap_apply, F.project]

include r in
private theorem vert_continuous {x : T} {a : T → D}
    (ha : ContinuousAt (fun y => (⟨y,a y⟩ : TT)) x) :
    ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (F.vert H e y (a y))⟩ : TX)) x := by
  simp only [F.vert_apply]
  exact r.vertical.continuousAt.comp (F.derivative_continuous ha)

omit [IsScalarTower ℝ ℂ D] [IsManifold 𝓘(ℝ,D) ∞ T] in
include res r in
private theorem continuous_dot {x : T} {a b : (y : T) → F.Space y}
    (ha : ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (a y)⟩ : TX)) x)
    (hb : ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (b y)⟩ : TX)) x) :
    ContinuousAt (fun y => realDot _ (a y) (b y)) x := by
  have h := r.hermitian res (p := F.u)
    (a := fun y => (e (F.u y)).toEuclidean.symm (a y))
    (b := fun y => (e (F.u y)).toEuclidean.symm (b y)) ha hb
  simp only [← Hermitian.Model.isometric (e (F.u _)), LinearEquiv.apply_symm_apply] at h
  exact Complex.continuous_re.continuousAt.comp h

omit [IsManifold 𝓘(ℝ,D) ∞ T] [IsScalarTower ℝ ℂ D] in
private theorem iota_I (y : T) (v : F.Space y) :
    F.inclusion e y (Complex.I • v) = I.J (F.u y) (F.inclusion e y v) := by
  obtain ⟨a, rfl⟩ := (e (F.u y)).toEuclidean.surjective v
  rw [← Hermitian.Model.complex, F.iota_coord, F.iota_coord, I.vertical]

omit [IsManifold 𝓘(ℝ,D) ∞ T] in
private theorem vert_eq (y : T) (v : D) :
    F.vert H e y v = ((J) y).A v - ((J) y).K v := by
  apply F.iota_injective e y
  rw [map_sub, F.vert_apply, Horizontal.verticalMap_apply, F.project, F.iota_A]
  change _ = _ - F.inclusion e y ((e (F.u y)).toEuclidean (ImmersedFamily.shift I θ H (F.u y) (F.π y v)))
  rw [F.iota_coord]
  change _ = _ - (H.lift (F.u y) (F.π y v) - (H.unshift I θ).lift (F.u y) (F.π y v))
  abel

omit [IsManifold 𝓘(ℝ,D) ∞ T] in
private theorem iota_t (y : T) (v : D) :
    F.inclusion e y (((J) y).op.t v) = (θ.theta (F.u y) (F.π y v)).val := by
  change F.inclusion e y (TypeParts.hol ((J) y).K v) = _
  rw [(F.shift_parts θ H e y _).1, F.iota_coord]

omit [IsManifold 𝓘(ℝ,D) ∞ T] in
private theorem iota_p (y : T) (v : D) :
    F.inclusion e y (((J) y).op.p v) =
    (2 : ℝ)⁻¹ • (F.inclusion e y (F.vert H e y v) -
      I.J (F.u y) (F.inclusion e y (F.vert H e y (Complex.I • v)))) +
    F.inclusion e y (((J) y).op.t v) := by
  rw [← F.iota_I, ← map_sub, ← map_smul, ← map_add, F.vert_eq (θ := θ), F.vert_eq (θ := θ)]
  apply congrArg (F.inclusion e y)
  change (2 : ℝ)⁻¹ • (((J) y).A v - Complex.I • ((J) y).A (Complex.I • v)) =
    _ + (2 : ℝ)⁻¹ • (((J) y).K v - Complex.I • ((J) y).K (Complex.I • v))
  rw [smul_sub Complex.I]
  module

omit [IsManifold 𝓘(ℝ,D) ∞ T] in
private theorem iota_b (y : T) (v : D) :
    F.inclusion e y (((J) y).op.b v) =
    F.inclusion e y (((J) y).op.q v) -
    (2 : ℝ)⁻¹ • (F.inclusion e y (F.vert H e y v) +
      I.J (F.u y) (F.inclusion e y (F.vert H e y (Complex.I • v)))) := by
  rw [← F.iota_I, ← map_add, ← map_smul, ← map_sub, F.vert_eq (θ := θ), F.vert_eq (θ := θ)]
  apply congrArg (F.inclusion e y)
  change (2 : ℝ)⁻¹ • (((J) y).K v + Complex.I • ((J) y).K (Complex.I • v)) =
    (2 : ℝ)⁻¹ • (((J) y).A v + Complex.I • ((J) y).A (Complex.I • v)) - _
  rw [smul_sub Complex.I]
  module

variable [IsManifold 𝓘(ℂ,D) 1 T]

include r in
private theorem coefficients {x : T} {a : T → D}
    (ha : ContinuousAt (fun y => (⟨y,a y⟩ : TT)) x) :
    ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (((J) y).op.p (a y))⟩ : TX)) x ∧
    ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (((J) y).op.b (a y))⟩ : TX)) x ∧
    ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (((J) y).op.q (a y))⟩ : TX)) x ∧
    ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (((J) y).op.t (a y))⟩ : TX)) x := by
  have hi := MetricTensor.continuousAt_smul x Complex.I a ha
  have hu := F.derivative_continuous ha
  have hv : ContinuousAt (fun y =>
      (⟨F.u y,I.J (F.u y) (F.du y (Complex.I • a y))⟩ : TX)) x :=
    r.complex.continuousAt.comp (F.derivative_continuous hi)
  have hq : ContinuousAt (fun y =>
      (⟨F.u y,F.inclusion e y (((J) y).op.q (a y))⟩ : TX)) x := by
    simp only [F.iota_q]
    rw [Bochner.continuousAt_tangent_iff F.smooth.continuous.continuousAt] at hu hv ⊢
    simp only [map_add, map_smul]
    exact (continuousAt_const (y := (2 : ℝ)⁻¹)).smul (hu.add hv)
  have ht : ContinuousAt (fun y =>
      (⟨F.u y,F.inclusion e y (((J) y).op.t (a y))⟩ : TX)) x := by
    simp only [F.iota_t, ← F.project]
    exact r.field.continuousAt.comp hu
  refine ⟨?_,?_,hq,ht⟩
  all_goals
    have hd := F.vert_continuous (e := e) r ha
    have he : ContinuousAt (fun y =>
        (⟨F.u y,I.J (F.u y) (F.inclusion e y (F.vert H e y (Complex.I • a y)))⟩ : TX)) x :=
      r.complex.continuousAt.comp (F.vert_continuous (e := e) r hi)
    rw [Bochner.continuousAt_tangent_iff F.smooth.continuous.continuousAt] at hd he hq ht ⊢
  · simp only [F.iota_p, map_add, map_smul, map_sub]
    exact ((continuousAt_const (y := (2 : ℝ)⁻¹)).smul (hd.sub he)).add ht
  · simp only [F.iota_b, map_sub, map_smul, map_add]
    exact hq.sub ((continuousAt_const (y := (2 : ℝ)⁻¹)).smul (hd.add he))

variable [FiniteDimensional ℝ D]
    (g : MetricTensor D T)
    (unit : ∀ y i j, g.form y (realFrame (f y) i) (realFrame (f y) j) =
      if i = j then 1 else 0)

omit [IsManifold 𝓘(ℂ,D) 1 T] in
include res r unit in
private theorem continuous_normal_trace (M : (y : T) → D →ₗ[ℝ] F.Space y)
    (reg : ∀ (x : T) (a : T → D), ContinuousAt (fun y => (⟨y,a y⟩ : TT)) x →
      ContinuousAt (fun y => (⟨F.u y,F.inclusion e y (M y (a y))⟩ : TX)) x)
    (k : ℂ) (hk : ‖k‖ = 1) (rotate : ∀ y v, M y (Complex.I • v) = k • M y v) :
    Continuous (fun y => ∑ i, ‖M y (f y i)‖ ^ 2) := by
  let A := fun y => (realDot _).compl₁₂ (M y) (M y)
  have eq (y : T) (v : D) : A y v v = ‖M y v‖ ^ 2 := by
    change realDot _ (M y v) (M y v) = _
    rw [realDot_apply]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (M y v)
  have rot (y : T) (v : D) : A y (Complex.I • v) (Complex.I • v) = A y v v := by
    rw [eq, eq, rotate, norm_smul, hk, one_mul]
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨c,hc⟩ := exists_basis D (fun y : T => TangentSpace 𝓘(ℝ,D) y) x
  have hA (i j) : ContinuousAt (fun y => A y (c y i) (c y j)) x := by
    have h (i) := reg x (fun y => c y i) (hc i)
    let u (i) (y : T) := M y (c y i)
    exact F.continuous_dot res r (a := u i) (b := u j) (h i) (h j)
  have ht := continuousAt_trace (T := fun _ : T => D) g.form c g.pos (x := x)
    (fun i j => g.regular x (fun y => c y i) (fun y => c y j) (hc i) (hc j))
    (fun y => realFrame (f y)) (fun y => unitary_expansion _ _ (unit y)) A hA
  simp only [Fintype.sum_sum_type, realFrame, Sum.elim_inl, Sum.elim_inr, rot] at ht
  simp only [eq] at ht
  refine (ht.div_const 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  ring

private def antiReal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : D →ₗ⋆[ℂ] E) : D →ₗ[ℝ] E where
  toFun := A
  map_add' := map_add A
  map_smul' c v := by
    change A (c • v) = c • A v
    rw [← IsScalarTower.algebraMap_smul ℂ c, ← IsScalarTower.algebraMap_smul ℂ c,
      map_smulₛₗ]
    simp

omit [IsManifold 𝓘(ℝ,D) ∞ T] [IsManifold 𝓘(ℂ,D) 1 T] [FiniteDimensional ℝ D] in
/-- The normal components of a multisection are the full coefficients. -/
theorem normal_eq (θ : HiggsTensor P) (H : Horizontal P)
    (e : (x : X) → Hermitian.Model (m x) (firstDim P x))
    (f : T → Module.Basis (Fin n) ℂ D) :
    Frame.normal (Frame.sampled (fun x => (F.jet θ H e x).op) f)
      (fun x => (F.jet θ H e x).tangent) =
        Frame.sampled (fun x => (F.jet θ H e x).op) f := by
  let C₁ := Frame.sampled (fun x => (F.jet θ H e x).op) f
  exact (congrArg (fun W : (x : T) → Submodule ℂ (F.Space x) => Frame.normal C₁ W)
    (funext (F.tangent_bot θ H e))).trans (Frame.normal_bot C₁)

local notation "C" => Frame.sampled (fun x => RelativeJet.op ((J) x)) f
local notation "F₀" => (fun x => RelativeJet.tangent ((J) x))
local notation "N" => Frame.normal (C) (F₀)

include res r unit in
/-- The two scalar densities in the degree criterion are continuous. The
source frame may be chosen independently at every point. -/
theorem continuous_energies_of_res :
    Continuous (Frame.prime (N)) ∧ Continuous (Frame.doublePrime (N)) := by
  rw [F.normal_eq θ H e f]
  have hp := F.continuous_normal_trace res f r g unit
    (fun y => ((J) y).op.p.restrictScalars ℝ)
    (fun _ _ ha => (F.coefficients (e := e) r ha).1)
    Complex.I Complex.norm_I (fun y v => map_smul ((J) y).op.p _ _)
  have ht := F.continuous_normal_trace res f r g unit
    (fun y => ((J) y).op.t.restrictScalars ℝ)
    (fun _ _ ha => (F.coefficients (e := e) r ha).2.2.2)
    Complex.I Complex.norm_I (fun y v => map_smul ((J) y).op.t _ _)
  have hI : ‖-Complex.I‖ = 1 := (norm_neg _).trans Complex.norm_I
  have hq := F.continuous_normal_trace res f r g unit
    (fun y => antiReal ((J) y).op.q)
    (fun _ _ ha => (F.coefficients (e := e) r ha).2.2.1)
    (-Complex.I) hI (fun y v => by
      change ((J) y).op.q (Complex.I • v) = -Complex.I • ((J) y).op.q v
      rw [map_smulₛₗ, Complex.conj_I])
  have hb := F.continuous_normal_trace res f r g unit
    (fun y => antiReal ((J) y).op.b)
    (fun _ _ ha => (F.coefficients (e := e) r ha).2.1)
    (-Complex.I) hI (fun y v => by
      change ((J) y).op.b (Complex.I • v) = -Complex.I • ((J) y).op.b v
      rw [map_smulₛₗ, Complex.conj_I])
  constructor
  · refine (hp.add hb).congr fun y => ?_
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    rfl
  · refine (hq.add ht).congr fun y => ?_
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    rfl

include d r unit in
theorem continuous_energies :
    Continuous (Frame.prime (N)) ∧ Continuous (Frame.doublePrime (N)) :=
  F.continuous_energies_of_res d.res f r g unit

include res r unit in
/-- The conjugate normal energy used in the second integral identity. -/
theorem continuous_conjugate_of_res : Continuous (Frame.conjugate (N)) := by
  rw [F.normal_eq θ H e f]
  let U := fun y => ((J) y).op.p.restrictScalars ℝ + ((J) y).op.t.restrictScalars ℝ
  let V₀ := fun y => antiReal ((J) y).op.q + antiReal ((J) y).op.b
  have hU : Continuous (fun y => ∑ i, ‖U y (f y i)‖ ^ 2) := by
    refine F.continuous_normal_trace (e := e) res f r g unit U ?_ Complex.I Complex.norm_I ?_
    · intro x a ha
      obtain ⟨hp,_,_,ht⟩ := F.coefficients (e := e) r ha
      rw [Bochner.continuousAt_tangent_iff F.smooth.continuous.continuousAt] at hp ht ⊢
      simp only [U, LinearMap.add_apply, map_add]
      exact hp.add ht
    · intro y v
      change ((J) y).op.p (Complex.I • v) + ((J) y).op.t (Complex.I • v) =
        Complex.I • (((J) y).op.p v + ((J) y).op.t v)
      rw [map_smul, map_smul, smul_add]
  have hV : Continuous (fun y => ∑ i, ‖V₀ y (f y i)‖ ^ 2) := by
    refine F.continuous_normal_trace (e := e) res f r g unit V₀ ?_ (-Complex.I)
      ((norm_neg _).trans Complex.norm_I) ?_
    · intro x a ha
      obtain ⟨_,hb,hq,_⟩ := F.coefficients (e := e) r ha
      rw [Bochner.continuousAt_tangent_iff F.smooth.continuous.continuousAt] at hb hq ⊢
      simp only [V₀, LinearMap.add_apply, map_add]
      exact hq.add hb
    · intro y v
      change ((J) y).op.q (Complex.I • v) + ((J) y).op.b (Complex.I • v) =
        -Complex.I • (((J) y).op.q v + ((J) y).op.b v)
      rw [map_smulₛₗ, map_smulₛₗ, Complex.conj_I, smul_add]
  refine (hU.add hV).congr fun y => ?_
  simp only [Pi.add_apply, ← Finset.sum_add_distrib]
  rfl

include d r unit in
theorem continuous_conjugate : Continuous (Frame.conjugate (N)) :=
  F.continuous_conjugate_of_res d.res f r g unit

end Geometry
end HolomorphicLift
end NonlinearBKNMorphism.Subfibrations
end
