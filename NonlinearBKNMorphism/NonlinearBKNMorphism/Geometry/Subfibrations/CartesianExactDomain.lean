import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianRealForm
import NonlinearBKNMorphism.Geometry.Correspondence.FiberPrimitive

/-! Exact Hamiltonians on Cartesian fibers for Lemma 5.25. -/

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
local instance exactCartesianModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance exactCartesianModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance exactCartesianSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance exactCartesianSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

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


open AdaptedCoordinates


variable (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
local notation "L" => connection P p hp H
local notation "g₁" => metric P p hp g

/-- The real fiber chart can be chosen independently on either side. Exactness
of contraction passes both ways, without any volume or compactness assumptions. -/
theorem pull_exactDomain (y : M) (W : {t : C // π₁ t = y} → E) :
    letI := atlas P p hp
    letI := manifold P p hp
    W ∈ exactDomain Q g₁ L y ↔
      (∀ t, realD E D π₁ t.val (W t) = 0) ∧
      pushField P p hp y rfl W ∈ exactDomain P g H (p y) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  let F := RealFiber.slice P g H (p y)
  let G := RealFiber.slice Q g₁ L y
  let T := slice P p hp g H y
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := exactDomain_pull (P := Q) (g := g₁) (H := L) (s := y)
      (ξ := W) h T.e T.smooth
    refine ⟨h.1,?_,u,hu,?_⟩
    · intro x
      let t := onFiber P p y rfl x
      have h₁ := (smooth P p hp).compatible hp P.smooth t.val (W t)
      exact h₁.symm.trans ((congrArg (realD D B p t.val.val.1) (h.1 t)).trans (map_zero _))
    · intro z
      refine Eq.trans ?_ (congrFun (slice_contraction P p hp g H y W) z)
      exact ContinuousLinearMap.ext (he z)
  · rintro ⟨hv,h⟩
    let q : Y → {x : X // P.f x = p y} := fun z => fiberHomeomorph p P.f y (G.e z)
    have hq : ContMDiff 𝓘(ℝ,V) IX ∞ (fun z => (q z).val) :=
      (smooth P p hp).right.comp (show ContMDiff 𝓘(ℝ,V) IE ∞ G.incl from G.smooth)
    obtain ⟨u,hu,he⟩ := exactDomain_pull (P := P) (g := g) (H := H) (s := p y)
      (ξ := pushField P p hp y rfl W) h q hq
    refine ⟨hv,u,hu,?_⟩
    intro z
    apply ContinuousLinearMap.ext
    intro a
    have hz : onFiber P p y rfl (q z) = G.e z :=
      (fiberHomeomorph p P.f y).symm_apply_apply (G.e z)
    have hw : pushField P p hp y rfl W (q z) =
        Global.D E (B × V) π₂ (G.incl z) (W (G.e z)) := by
      change realD E (B × V) π₂ (onFiber P p y rfl (q z)).val (W (onFiber P p y rfl (q z))) = _
      rw [hz]
      rfl
    have hd : Global.D V (B × V) (fun t => (q t).val) z a =
        Global.D E (B × V) π₂ (G.incl z) (Global.D V E G.incl z a) :=
      DFunLike.congr_fun (mfderiv_comp z
        (((smooth P p hp).right (G.incl z)).mdifferentiableAt (by simp))
        ((G.smooth z).mdifferentiableAt (by simp))) a
    have eq (t : C) (a b : E) :
        val (connectionTwo (P := Q) g₁ L) t ![a,b] =
          val (connectionTwo g H) t.val.2
            ![Global.D E (B × V) π₂ t a,Global.D E (B × V) π₂ t b] := by
      rw [metric_two P p hp g H,val_pull]
      rfl
    refine (he z a).trans ?_
    change _ = G.contraction W z a
    erw [hw,hd,SymplecticSlice.contraction_eval,eq]
    rfl

variable {θ : AlmostHiggsField P} (d : RealFormData P θ)
  [PreconnectedSpace Y] (hhol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)

/-- The first comoment assumption, using exactness even on a noncompact fiber. -/
theorem pullRealForm_exact (hd : d.HasHamiltonians g H) :
    letI := atlas P p hp
    letI := manifold P p hp
    (pullRealForm P p hp H d hhol).HasHamiltonians g₁ L := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro y Z hz
  apply (pull_exactDomain P p hp g H y (fun t => (realVertical Q t.val (Z t)).val)).mpr
  exact ⟨fun t => (realVertical Q t.val (Z t)).property,hd (p y) (pushSections P p hp y Z) hz⟩

end NonlinearBKNMorphism.Subfibrations.Cartesian
