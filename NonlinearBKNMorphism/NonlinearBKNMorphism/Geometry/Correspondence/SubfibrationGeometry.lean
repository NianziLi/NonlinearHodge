import NonlinearBKNMorphism.Geometry.Correspondence.HorizontalSubfibration
import NonlinearBKNMorphism.Geometry.Correspondence.GraphStokes

/-!
# A family immersed in an actual complex fiber bundle

The projected map is a submersion. The immersion is complex linear only
along the fibers. Flatness and the Higgs condition below use ordinary
tangent spaces, with no reference to a local frame or to a metric.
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


structure ImmersedFamily (I : TotalJ P) (D : Type d) (T : Type t)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [TopologicalSpace T] [ChartedSpace D T] where
  u : T → X
  smooth : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B × V) ∞ u
  surj : Function.Surjective (P.f ∘ u)
  π : T → D →ₗ[ℂ] B
  projection : ∀ x v, π x v = mfderiv 𝓘(ℝ,D) 𝓘(ℝ,B) (P.f ∘ u) x v
  onto : ∀ x, Function.Surjective (π x)
  hol : ∀ x v, π x v = 0 → mfderiv 𝓘(ℝ,D) 𝓘(ℝ,B × V) u x (Complex.I • v) =
    I.J (u x) (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,B × V) u x v)
  immersion : ∀ x v, π x v = 0 → mfderiv 𝓘(ℝ,D) 𝓘(ℝ,B × V) u x v = 0 → v = 0

namespace ImmersedFamily

variable (F : ImmersedFamily I D T) (θ : HiggsTensor P) (H : Horizontal P)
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

omit [IsScalarTower ℝ ℂ D] in
theorem injective (x : T) : Function.Injective (F.du x) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => F.immersion x v ?_ hv
  rw [← F.project, hv, map_zero]

def derivative (G : Horizontal P) (x : T) : D →ₗ[ℝ] verticalSpace B V P.f (F.u x) :=
  (F.du x - (G.lift (F.u x)).comp ((F.π x).restrictScalars ℝ)).codRestrict _ fun v => by
    rw [LinearMap.mem_ker]
    change bundleD (B := B) (V := V) P.f (F.u x)
      (F.du x v - G.lift (F.u x) (F.π x v)) = 0
    rw [map_sub, F.project, G.base, sub_self]

theorem derivative_val (G : Horizontal P) (x : T) (v : D) :
    (F.derivative G x v).val = F.du x v - G.lift (F.u x) (F.π x v) := rfl

theorem vertical_val (G : Horizontal P) (x : T) (v : D) (hv : F.π x v = 0) :
    (F.derivative G x v).val = F.du x v := by
  rw [F.derivative_val, hv, map_zero, sub_zero]

def shift (I : TotalJ P) (θ : HiggsTensor P) (H : Horizontal P) (x : X) :
    B →ₗ[ℝ] verticalSpace B V P.f x :=
  (H.lift x - (H.unshift I θ).lift x).codRestrict _ fun v => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, H.base, Horizontal.base, sub_self]

theorem shift_eq (x : X) (r : B) :
    shift I θ H x r = θ.theta x r + H.anti I x r := by
  apply Subtype.ext
  change H.lift x r - (H.unshift I θ).lift x r = (θ.theta x r).val + (H.anti I x r).val
  rw [H.decomposition I θ x r]
  abel

theorem anti_I (x : X) (r : B) : H.anti I x (Complex.I • r) = -(P.J x (H.anti I x r)) := by
  apply Subtype.ext
  rw [Submodule.coe_neg, ← I.vertical]
  simp only [Horizontal.anti, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, map_smul,
    map_add, I.square]
  module

def jet (x : T) : RelativeJet D B (F.Space x) where
  π := F.π x
  onto := F.onto x
  A := (e (F.u x)).toEuclidean.toLinearMap.comp (F.derivative (H.unshift I θ) x)
  K := (e (F.u x)).toEuclidean.toLinearMap.comp (shift I θ H (F.u x))
  fiber v hv := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← Hermitian.Model.complex]
    apply congrArg (e (F.u x)).toEuclidean
    apply Subtype.ext
    rw [← I.vertical, F.vertical_val _ x v hv, F.vertical_val _ _ _ (by rw [map_smul,hv,smul_zero])]
    exact F.hol x v hv

def inclusion (x : T) : F.Space x →ₗ[ℝ] RealT B V (F.u x) :=
  (verticalSpace B V P.f (F.u x)).subtype.comp (e (F.u x)).toEuclidean.symm.toLinearMap

def realization : Realization (E := B × V) (Z := X) (F.jet θ H e) where
  u := F.u
  diff := F.smooth.mdifferentiable (by decide)
  H x := (H.unshift I θ).lift (F.u x)
  ι := F.inclusion e
  split x v := by
    change F.du x v = (H.unshift I θ).lift (F.u x) (F.π x v) +
      ((e (F.u x)).toEuclidean.symm ((e (F.u x)).toEuclidean
        (F.derivative (H.unshift I θ) x v))).val
    rw [LinearEquiv.symm_apply_apply, F.derivative_val, add_sub_cancel]


/-- The actual image of the vertical tangent, inside the ambient tangent space. -/
def InFiber (x : T) (z : RealT B V (F.u x)) : Prop :=
  ∃ w, F.π x w = 0 ∧ F.du x w = z

/-- The total connection respects the immersed family. -/
def IsFlat : Prop := ∀ x v, F.InFiber x (F.du x v - H.lift (F.u x) (F.π x v))

/-- Both the antilinear differential and the Higgs tensor take values in
the tangent to the immersed fiber. -/
def IsHiggs : Prop := ∀ x v,
  F.InFiber x ((2 : ℝ)⁻¹ • (F.du x v + I.J (F.u x) (F.du x (Complex.I • v)))) ∧
  F.InFiber x (θ.theta (F.u x) (F.π x v)).val

theorem unshift_I (x : X) (r : B) :
    (H.unshift I θ).lift x (Complex.I • r) = I.J x ((H.unshift I θ).lift x r) := by
  simp only [Horizontal.unshift, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.id_apply, Submodule.subtype_apply, smul_smul,
    Complex.I_mul_I, neg_one_smul, map_neg, map_smul, map_sub, I.square, θ.linear_I, I.vertical]
  module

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

theorem tangent_iff (x : T) (z : F.Space x) :
    z ∈ ((J) x).tangent ↔ F.InFiber x (F.inclusion e x z) := by
  rw [RelativeJet.tangent_iff]
  refine exists_congr fun v => and_congr_right fun hv => ?_
  rw [← (F.iota_injective e x).eq_iff, F.iota_A]
  change F.π x v = 0 at hv
  rw [hv, map_zero, sub_zero]

theorem iota_q (x : T) (v : D) : F.inclusion e x (((J) x).op.q v) =
    (2 : ℝ)⁻¹ • (F.du x v + I.J (F.u x) (F.du x (Complex.I • v))) := by
  have rot (z : F.Space x) : F.inclusion e x (Complex.I • z) = I.J (F.u x) (F.inclusion e x z) := by
    obtain ⟨a, rfl⟩ := (e (F.u x)).toEuclidean.surjective z
    rw [← Hermitian.Model.complex, F.iota_coord, F.iota_coord, I.vertical]
  change F.inclusion e x ((2 : ℝ)⁻¹ • (((J) x).A v + Complex.I • ((J) x).A (Complex.I • v))) = _
  rw [map_smul, map_add, rot, F.iota_A, F.iota_A, map_smul (F.π x), unshift_I, map_sub, I.square]
  module

theorem shift_parts (x : T) (r : B) :
    TypeParts.hol ((J) x).K r = (e (F.u x)).toEuclidean (θ.theta (F.u x) r) ∧
    TypeParts.anti ((J) x).K r = (e (F.u x)).toEuclidean (H.anti I (F.u x) r) := by
  have hk (s : B) : ((J) x).K s = (e (F.u x)).toEuclidean (θ.theta (F.u x) s) +
      (e (F.u x)).toEuclidean (H.anti I (F.u x) s) := by
    change (e (F.u x)).toEuclidean (shift I θ H (F.u x) s) = _
    rw [shift_eq, map_add]
  suffices ht : TypeParts.hol ((J) x).K r = (e (F.u x)).toEuclidean (θ.theta (F.u x) r) by
    have h := TypeParts.add ((J) x).K r
    rw [ht, hk] at h
    exact ⟨ht,add_left_cancel h⟩
  change (2 : ℝ)⁻¹ • (((J) x).K r - Complex.I • ((J) x).K (Complex.I • r)) = _
  rw [hk, hk, θ.linear_I, anti_I, map_neg, Hermitian.Model.complex, Hermitian.Model.complex,
    smul_add, smul_neg, smul_smul, smul_smul, Complex.I_mul_I, neg_one_smul, neg_one_smul]
  module

theorem flat_iff : F.IsFlat H ↔ ∀ x, ((J) x).Flat := by
  refine forall_congr' fun x => forall_congr' fun v => ?_
  rw [F.tangent_iff θ H e, map_sub, F.iota_A]
  change _ ↔ F.InFiber x (_ - F.inclusion e x ((e (F.u x)).toEuclidean (shift I θ H (F.u x) (F.π x v))))
  rw [F.iota_coord]
  change _ ↔ F.InFiber x (_ - (H.lift (F.u x) (F.π x v) - (H.unshift I θ).lift (F.u x) (F.π x v)))
  rw [sub_sub_sub_cancel_right]

theorem higgs_iff : F.IsHiggs θ ↔ ∀ x, ((J) x).Higgs := by
  refine forall_congr' fun x => forall_congr' fun v => ?_
  rw [F.tangent_iff θ H e, F.tangent_iff θ H e, F.iota_q]
  change _ ↔ _ ∧ F.InFiber x (F.inclusion e x (TypeParts.hol ((J) x).K (F.π x v)))
  rw [(F.shift_parts θ H e x _).1, F.iota_coord]

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
