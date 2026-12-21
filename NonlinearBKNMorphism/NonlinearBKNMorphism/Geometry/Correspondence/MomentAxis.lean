import NonlinearBKNMorphism.Geometry.Correspondence.TotalExterior
import NonlinearBKNMorphism.Geometry.Correspondence.FiberAdapted

/-!
# The Hamiltonian of the difference field

Constant base coordinates give local fields in the domain of the
comoment. Their horizontal brackets compute the exterior covariant
derivative, without assuming that the connection is relatively
holomorphic.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections LocalField TopologicalSpace Global VectorField
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z l k p

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
  {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
  {m : FiberComoment B V P.f} {Ω : Subfibrations.TwoForm (B × V) X}

open Bochner GeometricData MeasureTheory

local instance kAxisBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance kAxisBundleReal : IsManifold 𝓘(ℝ,B) ∞ S := realBaseSmooth B S

open Subfibrations NonlinearBKNMorphism.Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232

set_option maxHeartbeats 900000


open SmoothMorphism Transgression

def kAxis (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (s : S) (b : B) (x : X) : TangentSpace 𝓘(ℝ,B × V) x :=
  kField θ θbar (baseAxis s b (P.f x)) x

theorem kField_neg (b : B) (x : X) :
    kField θ θbar b x = -(realField θ θbar b x + realField θ θbar b x) := by
  have he : θbar x (baseBar b) - θ.field x b =
      -(intrinsic θ θbar x b + intrinsic θ θbar x b) := by
    unfold intrinsic
    module
  simp only [kField,he,realVertical,Submodule.coe_neg,Submodule.coe_add,vr_neg,vr_add,realField]

theorem along_kAxis (m : FiberComoment B V P.f) (s : S) (b : B) (x : X) :
    m.value (kAxis θ θbar s b) x = m.value (kField θ θbar (baseAxis s b (P.f x))) x := by
  classical
  unfold FiberComoment.value
  have he : FiberComoment.along P.f (kAxis θ θbar s b) (P.f x) =
      FiberComoment.along P.f (kField θ θbar (baseAxis s b (P.f x))) (P.f x) := by
    funext y
    unfold FiberComoment.along kAxis
    rw [y.property]
  simp only [he]

variable (hm : FiberDomain θ θbar m)

include hm in
theorem FiberDomain.kField_mem (s : S) (b : B) :
    FiberComoment.along P.f (kField θ θbar b) s ∈ m.space s := by
  have he : FiberComoment.along P.f (kField θ θbar b) s =
      -(FiberComoment.along P.f (realField θ θbar b) s +
        FiberComoment.along P.f (realField θ θbar b) s) := funext fun y => kField_neg b y.val
  rw [he]
  exact (m.space _).neg_mem ((m.space _).add_mem (hm _ _) (hm _ _))

include hm in
theorem FiberDomain.kAxis_admissible (H : RealConnection B V P.f)
    (hs : SmoothConjugateField P θbar) (s : S) (b : B) :
    m.Admissible (kAxis θ θbar s b) s := by
  intro y hy
  have ha := (hm.admissible H hs s b y hy).1
  constructor
  · apply ((contMDiffAt_const (c := (-1 : ℝ)) (I := 𝓘(ℝ,B × V))
      (x := y) (n := ∞)).smul_section (ha.add_section ha)).congr_of_eventuallyEq
    filter_upwards with z
    change (⟨z,kAxis θ θbar s b z⟩ : TangentBundle 𝓘(ℝ,B × V) X) =
      ⟨z,(-1 : ℝ) • (realGenerator θ θbar s b z + realGenerator θ θbar s b z)⟩
    rw [neg_one_smul,kAxis,kField_neg]
    rfl
  · have he : FiberComoment.along P.f (kAxis θ θbar s b) (P.f y) =
        FiberComoment.along P.f (kField θ θbar (baseAxis s b (P.f y))) (P.f y) := by
      funext z
      unfold FiberComoment.along kAxis
      rw [z.property]
    rw [he]
    exact hm.kField_mem _ _

def kMoment (hm : FiberDomain θ θbar m) (x : X) : B →ₗ[ℝ] ℝ where
  toFun b := m.value (kField θ θbar b) x
  map_add' a b := by
    rw [FiberComoment.value_eq _ _ (hm.kField_mem _ (a+b)),
      FiberComoment.value_eq _ _ (hm.kField_mem _ a),
      FiberComoment.value_eq _ _ (hm.kField_mem _ b),← map_add]
    apply congrArg (m.μ x)
    apply Subtype.ext
    funext y
    change kField θ θbar (a+b) y.val = kField θ θbar a y.val + kField θ θbar b y.val
    have he : θbar y.val (baseBar (a+b)) - θ.field y.val (a+b) =
        (θbar y.val (baseBar a) - θ.field y.val a) +
        (θbar y.val (baseBar b) - θ.field y.val b) := by
      rw [map_add,map_add,map_add]
      abel
    simp only [kField,he,realVertical,Submodule.coe_add,vr_add]
  map_smul' r b := by
    rw [FiberComoment.value_eq _ _ (hm.kField_mem _ (r • b)),
      FiberComoment.value_eq _ _ (hm.kField_mem _ b),RingHom.id_apply,← map_smul]
    apply congrArg (m.μ x)
    apply Subtype.ext
    funext y
    change kField θ θbar (r • b) y.val = r • kField θ θbar b y.val
    have he : θbar y.val (baseBar (r • b)) - θ.field y.val (r • b) =
        (r : ℂ) • (θbar y.val (baseBar b) - θ.field y.val b) := by
      have hr : r • b = (r : ℂ) • b := RCLike.real_smul_eq_coe_smul (K := ℂ) r b
      rw [hr,map_smulₛₗ,map_smul,map_smul,
        Complex.conj_ofReal,smul_sub]
    simp only [kField,he,realVertical,Submodule.coe_smul_of_tower,vr_smul,
      Complex.ofReal_re,Complex.ofReal_im,zero_smul,sub_zero]

def kBracket (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (s : S) (a b : B) :=
  mlieBracket 𝓘(ℝ,B × V) (horizontalAxis H s a) (kAxis θ θbar s b)

def kCovariant (H : RealConnection B V P.f)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (m : FiberComoment B V P.f) (x : X) (a b : B) : ℝ :=
  m.value (kBracket H θ θbar (P.f x) a b) x - m.value (kBracket H θ θbar (P.f x) b a) x

end NonlinearBKNMorphism.Graphs.Hamiltonian
