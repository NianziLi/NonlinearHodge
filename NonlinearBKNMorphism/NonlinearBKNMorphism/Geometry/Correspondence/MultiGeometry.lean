import NonlinearBKNMorphism.Geometry.Correspondence.SubfibrationGeometry
import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionMorphism
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersedDegree

/-!
# Lifts over a holomorphic map, including branch points

The zero-dimensional case uses the section of the pullback to the source.
Its projection onto the source is the identity, while the original base
map may have critical points. The differential of the latter is retained
explicitly in all pullbacks and in the shifted field.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open MeasureTheory
noncomputable section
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


structure HolomorphicLift (I : TotalJ P) (D : Type d) (T : Type t)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [TopologicalSpace T] [ChartedSpace D T] where
  u : T → X
  smooth : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B × V) ∞ u
  π : T → D →ₗ[ℂ] B
  projection : ∀ x v, π x v = mfderiv 𝓘(ℝ,D) 𝓘(ℝ,B) (P.f ∘ u) x v

namespace HolomorphicLift

open ImmersedFamily

private theorem split_scalar {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedSpace ℂ M] [IsScalarTower ℝ ℂ M] (z : ℂ) (v : M) :
    z • v = z.re • v + z.im • (Complex.I • v) := by
  calc
    _ = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) • v := by rw [Complex.re_add_im]
    _ = _ := by
      rw [add_smul, mul_smul, ← IsScalarTower.algebraMap_smul ℂ z.re,
        ← IsScalarTower.algebraMap_smul ℂ z.im]
      rfl

/-- Any smooth lift of a holomorphic map gives these data, with no rank condition. -/
def ofMap (I : TotalJ P) (q : T → S) (hq : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) q)
    (u : T → X) (hu : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B × V) ∞ u) (over : P.f ∘ u = q) :
    HolomorphicLift I D T where
  u := u
  smooth := hu
  π x := {
    toFun := fun v => mfderiv 𝓘(ℝ,D) 𝓘(ℝ,B) (P.f ∘ u) x v
    map_add' := fun v w => map_add (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,B) (P.f ∘ u) x) v w
    map_smul' := fun z v => by
      let A := (show D →ₗ[ℝ] B from (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,B) (P.f ∘ u) x).toLinearMap)
      have h : A (Complex.I • v) = Complex.I • A v :=
        (Graphs.Suspension.complex_iff x ((P.smooth.comp hu).mdifferentiable (by simp) x)).mp
          (by rw [over]; exact hq x) v
      change A (z • v) = z • A v
      rw [split_scalar z v, split_scalar z (A v), map_add, map_smul, map_smul, h] }
  projection _ _ := rfl

variable (F : HolomorphicLift I D T) (θ : HiggsTensor P) (H : Horizontal P)
    {m : (x : X) → Hermitian _ (P.J x)}
    (e : (x : X) → Hermitian.Model (m x) (firstDim P x))

abbrev Space (x : T) := EuclideanSpace ℂ (Fin (firstDim P (F.u x)))

def du (x : T) : D →ₗ[ℝ] RealT B V (F.u x) :=
  (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,B × V) F.u x).toLinearMap

omit [IsScalarTower ℝ ℂ D] in
theorem project (x : T) (v : D) :
    bundleD (B := B) (V := V) P.f (F.u x) (F.du x v) = F.π x v := by
  rw [F.projection, mfderiv_comp x (P.smooth.mdifferentiable (by decide) (F.u x))
    (F.smooth.mdifferentiable (by decide) x)]
  rfl

def derivative (G : Horizontal P) (x : T) : D →ₗ[ℝ] verticalSpace B V P.f (F.u x) :=
  (F.du x - (G.lift (F.u x)).comp ((F.π x).restrictScalars ℝ)).codRestrict _ fun v => by
    rw [LinearMap.mem_ker]
    change bundleD (B := B) (V := V) P.f (F.u x)
      (F.du x v - G.lift (F.u x) (F.π x v)) = 0
    rw [map_sub, F.project, G.base, sub_self]

theorem derivative_val (G : Horizontal P) (x : T) (v : D) :
    (F.derivative G x v).val = F.du x v - G.lift (F.u x) (F.π x v) := rfl


/-- Relative jet of the section of the pullback. -/
def jet (x : T) : RelativeJet D D (F.Space x) where
  π := LinearMap.id
  onto := Function.surjective_id
  A := (e (F.u x)).toEuclidean.toLinearMap.comp (F.derivative (H.unshift I θ) x)
  K := ((e (F.u x)).toEuclidean.toLinearMap.comp
    (shift I θ H (F.u x))).comp ((F.π x).restrictScalars ℝ)
  fiber v hv := by
    change v = 0 at hv
    rw [hv, smul_zero, map_zero, smul_zero]

def inclusion (x : T) : F.Space x →ₗ[ℝ] RealT B V (F.u x) :=
  (verticalSpace B V P.f (F.u x)).subtype.comp (e (F.u x)).toEuclidean.symm.toLinearMap

def realization : Realization (E := B × V) (Z := X) (F.jet θ H e) where
  u := F.u
  diff := F.smooth.mdifferentiable (by decide)
  H x := ((H.unshift I θ).lift (F.u x)).comp ((F.π x).restrictScalars ℝ)
  ι := F.inclusion e
  split x v := by
    change F.du x v = (H.unshift I θ).lift (F.u x) (F.π x v) +
      ((e (F.u x)).toEuclidean.symm ((e (F.u x)).toEuclidean
        (F.derivative (H.unshift I θ) x v))).val
    rw [LinearEquiv.symm_apply_apply, F.derivative_val, add_sub_cancel]



/-- Horizontality for the shifted connection. -/
def IsFlat : Prop := ∀ x v, F.du x v = H.lift (F.u x) (F.π x v)

/-- The lift is holomorphic and the pulled-back Higgs tensor vanishes. -/
def IsHiggs : Prop := ∀ x v,
  F.du x (Complex.I • v) = I.J (F.u x) (F.du x v) ∧ θ.theta (F.u x) (F.π x v) = 0

local notation "J" => F.jet θ H e

omit [IsScalarTower ℝ ℂ D] in
theorem iota_coord (x : T) (v : verticalSpace B V P.f (F.u x)) :
    F.inclusion e x ((e (F.u x)).toEuclidean v) = v.val := by
  change ((e (F.u x)).toEuclidean.symm ((e (F.u x)).toEuclidean v)).val = v.val
  rw [LinearEquiv.symm_apply_apply]

theorem iota_A (x : T) (v : D) : F.inclusion e x (((J) x).A v) =
    F.du x v - (H.unshift I θ).lift (F.u x) (F.π x v) :=
  F.iota_coord e x (F.derivative _ x v)

omit [IsScalarTower ℝ ℂ D] in
theorem iota_injective (x : T) : Function.Injective (F.inclusion e x) :=
  Subtype.val_injective.comp (e (F.u x)).toEuclidean.symm.injective


/-- Even at critical points of the map to the original base the
tangent to a point fiber is zero. -/
theorem tangent_bot (x : T) : ((J) x).tangent = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  obtain ⟨v,hv,rfl⟩ := (((J) x).tangent_iff z).mp hz
  change v = 0 at hv
  rw [hv, map_zero]
  exact Submodule.zero_mem _

theorem iota_q (x : T) (v : D) : F.inclusion e x (((J) x).op.q v) =
    (2 : ℝ)⁻¹ • (F.du x v + I.J (F.u x) (F.du x (Complex.I • v))) := by
  have rot (z : F.Space x) : F.inclusion e x (Complex.I • z) = I.J (F.u x) (F.inclusion e x z) := by
    obtain ⟨a, rfl⟩ := (e (F.u x)).toEuclidean.surjective z
    rw [← Hermitian.Model.complex, F.iota_coord, F.iota_coord, I.vertical]
  change F.inclusion e x ((2 : ℝ)⁻¹ • (((J) x).A v + Complex.I • ((J) x).A (Complex.I • v))) = _
  rw [map_smul, map_add, rot, F.iota_A, F.iota_A, map_smul (F.π x), unshift_I, map_sub, I.square]
  module


theorem shift_parts (x : T) (v : D) :
    TypeParts.hol ((J) x).K v = (e (F.u x)).toEuclidean (θ.theta (F.u x) (F.π x v)) ∧
    TypeParts.anti ((J) x).K v = (e (F.u x)).toEuclidean (H.anti I (F.u x) (F.π x v)) := by
  have hk (w : D) : ((J) x).K w = (e (F.u x)).toEuclidean (θ.theta (F.u x) (F.π x w)) +
      (e (F.u x)).toEuclidean (H.anti I (F.u x) (F.π x w)) := by
    change (e (F.u x)).toEuclidean (shift I θ H (F.u x) (F.π x w)) = _
    rw [shift_eq, map_add]
  suffices ht : TypeParts.hol ((J) x).K v =
      (e (F.u x)).toEuclidean (θ.theta (F.u x) (F.π x v)) by
    have h := TypeParts.add ((J) x).K v
    rw [ht, hk] at h
    exact ⟨ht,add_left_cancel h⟩
  change (2 : ℝ)⁻¹ • (((J) x).K v - Complex.I • ((J) x).K (Complex.I • v)) = _
  rw [hk, hk, map_smul (F.π x), θ.linear_I, anti_I, map_neg, Hermitian.Model.complex,
    Hermitian.Model.complex, smul_add, smul_neg, smul_smul, smul_smul, Complex.I_mul_I,
    neg_one_smul, neg_one_smul]
  module

theorem flat_iff : F.IsFlat H ↔ ∀ x, ((J) x).Flat := by
  refine forall_congr' fun x => forall_congr' fun v => ?_
  rw [F.tangent_bot, Submodule.mem_bot, sub_eq_zero]
  rw [← show F.inclusion e x (((J) x).A v) =
      F.inclusion e x (((J) x).K (((J) x).π v)) ↔ _ from (F.iota_injective e x).eq_iff,
    F.iota_A]
  change _ ↔ _ = F.inclusion e x ((e (F.u x)).toEuclidean (shift I θ H (F.u x) (F.π x v)))
  rw [F.iota_coord]
  change _ ↔ _ = H.lift (F.u x) (F.π x v) - (H.unshift I θ).lift (F.u x) (F.π x v)
  exact sub_left_inj.symm

theorem higgs_iff : F.IsHiggs θ ↔ ∀ x, ((J) x).Higgs := by
  refine forall_congr' fun x => forall_congr' fun v => ?_
  rw [F.tangent_bot, Submodule.mem_bot, Submodule.mem_bot]
  refine and_congr ?_ ?_
  · have hi : ((J) x).op.q v = 0 ↔ F.inclusion e x (((J) x).op.q v) = 0 :=
      ⟨fun h => by rw [h, map_zero],fun h => (injective_iff_map_eq_zero _).mp (F.iota_injective e x) _ h⟩
    rw [hi, F.iota_q, smul_eq_zero, or_iff_right (by norm_num : (2 : ℝ)⁻¹ ≠ 0)]
    constructor
    · intro hv
      rw [hv, I.square, add_neg_cancel]
    · intro h
      have ht := congrArg (I.J (F.u x)) h
      rw [map_add, I.square, map_zero, ← sub_eq_add_neg, sub_eq_zero] at ht
      exact ht.symm
  · change _ ↔ TypeParts.hol ((J) x).K v = 0
    rw [(F.shift_parts θ H e x v).1, LinearEquiv.map_eq_zero_iff]

variable {n : ℕ} (f : T → Module.Basis (Fin n) ℂ D)

local notation "C" => Frame.sampled (fun x => RelativeJet.op ((J) x)) f
local notation "F₀" => (fun x => RelativeJet.tangent ((J) x))
local notation "N" => Frame.normal (C) (F₀)

theorem flat_frame : F.IsFlat H ↔ Frame.Flat (N) := by
  rw [F.flat_iff θ H e]
  exact forall_congr' fun x => ((J) x).flat_frame (f x)

theorem higgs_frame : F.IsHiggs θ ↔ Frame.Higgs (N) := by
  rw [F.higgs_iff θ H e]
  exact forall_congr' fun x => ((J) x).higgs_frame (f x)

end HolomorphicLift
end NonlinearBKNMorphism.Subfibrations
