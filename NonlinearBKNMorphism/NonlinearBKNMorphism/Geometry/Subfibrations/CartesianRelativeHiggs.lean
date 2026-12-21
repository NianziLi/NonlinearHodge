import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianFamily
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianFields
import NonlinearBKNMorphism.Geometry.Linearization.RelativeEquivalence

/-!
# Relative holomorphicity of the pulled Higgs field

The vertical bracket criterion requires only the original Higgs field
to be holomorphic along the fibers. The horizontal lift may be any
smooth connection. The base map can have critical points.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian

open Graphs Sections Graphs.ComplexCoordinates
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators

universe u v w z a

variable {B V D : Type u} {X : Type v} {S : Type w} {Y : Type z} {M : Type a}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (P : ComplexFiberBundleOver B V X S Y) (p : M → S)
  (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)
  (H : RealConnection B V P.f) (θ : AlmostHiggsField P)
  (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)

local instance relativeFieldRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance relativeFieldBase : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local notation "C" => Cartesian p P.f
local notation "Q" => bundle P p hp

open Graphs.Hamiltonian

set_option maxHeartbeats 1800000


open NonlinearBKNMorphism.Linearization.Curved NzLean.DifferentialGeometry.Lemma232

open PullFamily Filter

local notation "F" => D × V
local notation "E" => B × V

theorem pullHiggs_relative [PreconnectedSpace Y] (hs : SmoothConjugateField P θbar)
    (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p) (hθ : RelativeField θ) :
    letI := atlas P p hp
    letI := manifold P p hp
    RelativeField (P := Q) (pullHiggs P p hp H θ θbar hs) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  obtain ⟨O,ι,⟨c⟩⟩ := adapted_of_bundle P H
  let O' := fun t : C => regionOpens P p t hp (O t.val.2)
  let ι' := fun t : C => ι t.val.2
  let d : (t : C) → AdaptedCoordinates (P := Q) (connection P p hp H) t (O' t) (ι' t) :=
    fun t => PullFamily.adapted P p hp t (c t.val.2)
  let φ := pullHiggs P p hp H θ θbar hs
  let R : (y : C) → D → (Q).T10 y := fun y b => φ.field y b
  have ht (t : C) (b : D) :
      DifferentiableAt ℂ ((d t).fiberReading R b) (d t).point.2 := by
    let q := c t.val.2
    let i : ι t.val.2 := (d t).index
    let a := (d t).point
    let w := param P p t a
    let v := realD D B p (pointOf (D := D) P p t a.1) b
    have hw : w ∈ O t.val.2 :=
      (show a ∈ region (D := D) P p t (O t.val.2) from (d t).mem).2.2
    have hy : w ∈ (q.productChart i).c.target := ⟨q.charts.mem i hw,hw⟩
    have hn : Tendsto (fun z => (a.1,z)) (𝓝 a.2) (𝓝 a) :=
      continuousAt_const.prodMk_nhds continuousAt_id
    apply (hθ.real_relative (q.productChart i) w hy v).congr_of_eventuallyEq
    filter_upwards [hn.eventually ((O' t).isOpen.eventually_mem (d t).mem)] with z hz
    let r : F := (a.1,z)
    have hr : r ∈ region (D := D) P p t (O t.val.2) := hz
    let y := write (D := D) P p t q i r
    have he : y ∈ imageRegion (D := D) P p t q i := (PullFamily.chart P p t q hp i).map_source hr
    let u := (realHiggs Q φ).theta y b
    change (realD F F (readBack (D := D) P p t q i) y u.val).2 = _
    refine (read_derivative P p hp t q i he u.val).trans ?_
    have h₁ : y.val.1 = pointOf (D := D) P p t a.1 := congrArg Prod.fst
      (write_val (D := D) P p t q i hr)
    have h₂ : y.val.2 = q.charts.p i (param P p t r) := congrArg Prod.snd
      (write_val (D := D) P p t q i hr)
    have hu : realD F E (forget p P.f) y u.val =
        ((realHiggs P θ).theta y.val.2 (realD D B p y.val.1 b)).val :=
      congrArg Subtype.val (pullHiggs_val P p hp H θ θbar hs hol y b)
    rw [hu,h₁,h₂]
    have hx := (q.charts.p i).map_source (q.charts.mem i hr.2.2)
    exact (q.read_snd i hx ((realHiggs P θ).theta _ v).val).symm
  have h := AdaptedCoordinates.preserves_vertical d ht
  intro a x ha
  exact h x a _ (φ.smooth (fun y => a ((Q).f y)) x ha) (Filter.Eventually.of_forall fun _ => rfl)

end NonlinearBKNMorphism.Subfibrations.Cartesian
