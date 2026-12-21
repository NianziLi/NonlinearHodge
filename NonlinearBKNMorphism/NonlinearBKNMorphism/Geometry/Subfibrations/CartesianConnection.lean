import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianTangent

/-!
# The smooth Ehresmann connection of a Cartesian pullback

The two components of the actual vertical projector on the fiber
product are zero and the original vertical projector.
-/

open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter Set

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian

universe u v w z a

variable {D B V : Type u} {M : Type a} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ,D) ∞ M]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]

  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]

variable (P : ComplexFiberBundleOver B V X S Y) (p : M → S)
    (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IE" => 𝓘(ℝ,D × V)
local notation "IS" => 𝓘(ℝ,B)

open Graphs

open Sections

local notation "C" => Cartesian p P.f
local notation "E" => D × V
local notation "TC" => TangentBundle IE C
local notation "TM" => TangentBundle IM M
local notation "TX" => TangentBundle IX X
local notation "IP" => ModelWithCorners.prod IM IX
local notation "TP" => TangentBundle IP (M × X)
local notation "TE" => ModelWithCorners.tangent IE
local notation "TD" => ModelWithCorners.tangent IM
local notation "TF" => ModelWithCorners.tangent IX
local notation "TQ" => ModelWithCorners.tangent IP

set_option maxHeartbeats 1300000

variable (H : RealConnection B V P.f)

open Graphs.SmoothMorphism

theorem over_lift (t : C) (b : D) :
    letI := atlas P p hp
    realD E D («over» p P.f) t (lift P p hp t (realHorizontal P H) b) = b :=
  congrArg Prod.fst (lift_val P p hp t (realHorizontal P H) b)

theorem forget_lift (t : C) (b : D) :
    letI := atlas P p hp
    realD E (B × V) (forget p P.f) t (lift P p hp t (realHorizontal P H) b) =
      H.lift t.val.2 (realD D B p t.val.1 b) :=
  congrArg Prod.snd (lift_val P p hp t (realHorizontal P H) b)

/-- The full pullback connection, including smoothness of its projector. -/
def connection (hp : ContMDiff IM IS ∞ p) (H : RealConnection B V P.f) :
    letI := atlas P p hp
    letI := manifold P p hp
    RealConnection D V («over» p P.f) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  let h := smooth P p hp
  let l (t : C) := lift P p hp t (realHorizontal P H)
  refine ⟨h.left,l,over_lift P p hp H,?_⟩
  intro t
  apply tangent_smooth_at P p hp
  · have h₀ : ContMDiff TE TD ∞ (fun u : TC => (⟨u.1.val.1,0⟩ : TM)) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace IM : M → Type _)).comp
        (h.left.comp (Bundle.contMDiff_proj _))
    apply (h₀ t).congr_of_eventuallyEq
    filter_upwards with u
    apply congrArg (fun v : D => (⟨u.1.val.1,v⟩ : TM))
    change realD E D («over» p P.f) u.1 ((show E from u.2) - l u.1
      (realD E D («over» p P.f) u.1 u.2)) = 0
    rw [map_sub,show ∀ b, realD E D («over» p P.f) u.1 (l u.1 b) = b from
      over_lift P p hp H u.1,sub_self]
  · apply ((H.smooth.comp (h.right.contMDiff_tangentMap (m := ∞) (by simp))) t).congr_of_eventuallyEq
    filter_upwards with u
    apply congrArg (fun v : B × V => (⟨u.1.val.2,v⟩ : TX))
    change realD E (B × V) (forget p P.f) u.1 ((show E from u.2) - l u.1
      (realD E D («over» p P.f) u.1 u.2)) =
        realD E (B × V) (forget p P.f) u.1 u.2 - (show B × V from H.lift u.1.val.2
          (realD (B × V) B P.f u.1.val.2 (realD E (B × V) (forget p P.f) u.1 u.2)))
    unfold l
    rw [map_sub,forget_lift]
    exact congrArg (fun b => realD E (B × V) (forget p P.f) u.1 u.2 -
      (show B × V from H.lift u.1.val.2 b)) (h.compatible hp P.smooth u.1 u.2)

theorem connection_forget (t : C) (b : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    realD E (B × V) (forget p P.f) t ((connection P p hp H).lift t b) =
      H.lift t.val.2 (realD D B p t.val.1 b) :=
  forget_lift P p hp H t b

theorem connection_vertical (t : C) (v : E) :
    letI := atlas P p hp
    letI := manifold P p hp
    fiberEquiv P p hp t (verticalProjection (connection P p hp H) t v) =
      verticalProjection H t.val.2 (realD E (B × V) (forget p P.f) t v) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  apply Subtype.ext
  change realD E (B × V) (forget p P.f) t
    (v - (show E from (connection P p hp H).lift t (realD E D («over» p P.f) t v))) =
      realD E (B × V) (forget p P.f) t v - (show B × V from H.lift t.val.2
        (realD (B × V) B P.f t.val.2 (realD E (B × V) (forget p P.f) t v)))
  rw [map_sub,connection_forget,(smooth P p hp).compatible hp P.smooth]

end NonlinearBKNMorphism.Subfibrations.Cartesian
