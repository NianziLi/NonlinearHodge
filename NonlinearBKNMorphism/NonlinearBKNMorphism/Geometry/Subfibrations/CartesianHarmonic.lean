import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianRegularImage
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianComoment
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianMetric
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianPreservation
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianRelativePair

/-!
# Harmonic curvature equations on actual pullback bundles

The relative pair, the preservation of the fiber form and membership
of the real generators in the comoment domain are transported. For the
two maps occurring in a subfibration the curvature equations on the
Cartesian bundle are equivalent to those on the original bundle.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Graphs.Hamiltonian
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open Filter
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)


universe a

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (p : M → S) (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "E" => D × V
local instance pullhmModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance pullhmModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance pullhmSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance pullhmSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

local notation "C" => Cartesian p P.f
local notation "π₁" => «over» p P.f
local notation "π₂" => forget p P.f
local notation "Q" => bundle P p hp
local notation "IM" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IE" => 𝓘(ℝ,D × V)
local notation "IS" => 𝓘(ℝ,B)

open Coupling Coupling.Global
open NzLean.RelativelyKahlerFibrations.Definition42

set_option maxHeartbeats 1300000


open Graphs VectorField
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open Linearization.RealChart

variable (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f) (θ : AlmostHiggsField P)
  (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
  (hb : SmoothConjugateField P θbar) (hol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)

local notation "L" => connection P p hp H
local notation "φ" => pullHiggs P p hp H θ θbar hb
local notation "ψ" => pullConjugate P p hp H θ θbar hb
local notation "g₁" => metric P p hp g

theorem metric_preserved (hg : PreservesFiberForm g H) :
    letI := atlas P p hp
    letI := manifold P p hp
    PreservesFiberForm (P := Q) g₁ L := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  exact preserves_pull P p hp g H hg g₁ (metric_apply P p hp g)

theorem metric_two :
    letI := atlas P p hp
    letI := manifold P p hp
    connectionTwo (P := Q) g₁ L = pullTwo E π₂ (connectionTwo g H) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  exact connection_two P p hp g H g₁ (metric_apply P p hp g)

private theorem twice_realField (x : X) (b : B) :
    (2 : ℝ) • (show B × V from realField θ θbar b x) =
      ((realHiggs P θ).theta x b).val - (realVertical P x (θbar x (baseBar b))).val := by
  have h := real_shift_difference (θ := θ) (θbar := θbar) x b
  refine h.symm.trans ?_
  change vr (θ.field x b).val + (-vr (θbar x (baseBar b)).val) = _
  rw [← sub_eq_add_neg]
  rfl

include hol

theorem realField_forget (t : C) (a : D) :
    letI := atlas P p hp
    letI := manifold P p hp
    realD E (B × V) π₂ t (realField φ ψ a t) =
      realField θ θbar (realD D B p t.val.1 a) t.val.2 := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  apply smul_right_injective (B × V) (show (2 : ℝ) ≠ 0 by norm_num)
  refine (map_smul (realD E (B × V) π₂ t) (2 : ℝ) (show E from realField φ ψ a t)).symm.trans ?_
  refine (congrArg (realD E (B × V) π₂ t) (twice_realField Q φ ψ t a)).trans ?_
  refine Eq.trans ?_ (twice_realField P θ θbar t.val.2 (realD D B p t.val.1 a)).symm
  erw [map_sub]
  exact congrArg₂ (fun u v : B × V => u - v)
    (congrArg Subtype.val (pullHiggs_val P p hp H θ θbar hb hol t a))
    (congrArg Subtype.val (pullConjugate_val P p hp H θ θbar hb hol t a))

theorem pull_domain {m : FiberComoment B V P.f} (h : FiberDomain θ θbar m) :
    letI := atlas P p hp
    letI := manifold P p hp
    FiberDomain (P := Q) φ ψ (comoment P p m hp) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro y a
  constructor
  · intro t
    exact (realVertical Q t.val (Hamiltonian.intrinsic φ ψ t.val a)).property
  · intro s hy
    have e : pushField P p hp y hy
        (FiberComoment.along π₁ (realField φ ψ a) y) =
        FiberComoment.along P.f (realField θ θbar (realD D B p y a)) s := by
      funext x
      exact realField_forget P p hp H θ θbar hb hol (onFiber P p y hy x).val a
    erw [e]
    exact h s _

/-- Lemma 5.26, including the ramified case. -/
theorem harmonic_pullback [PreconnectedSpace Y] (hg : PreservesFiberForm g H)
    (h : RelativePair H θ θbar) (surj : Function.Surjective p)
    (rank : Module.finrank ℂ D = Module.finrank ℂ B ∨
      ∀ y, Function.Surjective (realD D B p y)) :
    letI := atlas P p hp
    letI := manifold P p hp
    RelativePair (P := Q) L φ ψ ∧ PreservesFiberForm (P := Q) g₁ L ∧
    ((Flat (totalConnection Q L φ ψ (pullConjugate_smooth P p hp H θ θbar hb)) ∧
      PseudoFlat (P := Q) L φ) ↔
      Flat (totalConnection P H θ θbar hb) ∧ PseudoFlat H θ) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  have hd : DenseRegular D B p := rank.elim (regular_of_equal_dimension p hp hol surj)
    (regular_of_submersion p surj)
  exact ⟨pullRelativePair P p hp H θ θbar h,metric_preserved P p hp g H hg,
    and_congr (flat_pull_iff P p hp H θ θbar hb hol hd)
      (pseudoFlat_pull_iff P p hp H θ θbar hb hol hd)⟩

end NonlinearBKNMorphism.Subfibrations.Cartesian
