import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianBundle
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianConnection
import NonlinearBKNMorphism.Geometry.Subfibrations.MixedBaseChange

/-!
# Naturality of the vertical extension of a Kähler metric

The vertical extension commutes with pullback along the Cartesian
projection. In particular, symplecticity of the connection is preserved
without a global closed extension of the relative form.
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
local instance cartModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance cartModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance cartSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance cartSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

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

variable (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    {Ω : TwoForm (B × V) X}

local notation "L" => connection P p hp H

theorem connection_two :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ g' : FiberwiseKahlerMetric Q,
      (∀ t a b, g'.omegaRel.form t a b = g.omegaRel.form t.val.2
        (fiberEquiv P p hp t a) (fiberEquiv P p hp t b)) →
      connectionTwo g' L = pullTwo E π₂ (connectionTwo g H) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro g' h
  funext t
  apply ContinuousAlternatingMap.ext
  intro v
  have e : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [e,pullTwo_apply]
  change g'.omegaRel.form t (verticalProjection L t (v 0)) (verticalProjection L t (v 1)) =
    g.omegaRel.form t.val.2
      (verticalProjection H t.val.2 (realD E (B × V) π₂ t (v 0)))
      (verticalProjection H t.val.2 (realD E (B × V) π₂ t (v 1)))
  exact (h t (verticalProjection L t (v 0)) (verticalProjection L t (v 1))).trans
    (congrArg₂ (fun a b => g.omegaRel.form t.val.2 a b)
      (connection_vertical P p hp H t (v 0)) (connection_vertical P p hp H t (v 1)))

theorem induced_pull
    (ind : Bochner.Induces g H (fun x => bilinear (val Ω x))) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ g' : FiberwiseKahlerMetric Q,
      (∀ t a b, g'.omegaRel.form t a b = g.omegaRel.form t.val.2
        (fiberEquiv P p hp t a) (fiberEquiv P p hp t b)) →
      Bochner.Induces g' L (fun t => bilinear (val (pullTwo E π₂ Ω) t)) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro g' h
  refine ⟨fun t => bilinear_isAlt (val (pullTwo E π₂ Ω) t),?_,?_⟩
  · intro t a b
    change pullTwo E π₂ Ω t ![a.val,b.val] = _
    rw [pullTwo_apply,h]
    exact ind.restricts _ (fiberEquiv P p hp t a) (fiberEquiv P p hp t b)
  · intro t a b
    change pullTwo E π₂ Ω t ![(L).lift t a,b.val] = _
    rw [pullTwo_apply]
    change val Ω t.val.2 ![realD E (B × V) π₂ t ((L).lift t a),(fiberEquiv P p hp t b).val] = _
    rw [connection_forget]
    exact ind.orthogonal _ _ (fiberEquiv P p hp t b)

theorem preserves_pull (pres : PreservesFiberForm g H) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ g' : FiberwiseKahlerMetric Q,
      (∀ t a b, g'.omegaRel.form t a b = g.omegaRel.form t.val.2
        (fiberEquiv P p hp t a) (fiberEquiv P p hp t b)) →
      PreservesFiberForm g' L := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro g' h
  have d := smooth P p hp
  have e : P.f ∘ π₂ = p ∘ π₁ := funext fun t => t.property.symm
  have hc : Graphs.MixedClosed E B P.f (connectionTwo g H) :=
    pres.mixed_closed (connectionTwo_induces g H) (connectionTwo_smooth g H)
  exact RestrictedMetric.preserves_of_mixed Q (pullTwo E π₂ (connectionTwo g H))
    (SmoothTwo.pull d.right (connectionTwo_smooth g H)) (hc.pull d.right d.left hp e)
    (induced_pull P p hp g H (connectionTwo_induces g H) g' h)

end NonlinearBKNMorphism.Subfibrations.Cartesian
