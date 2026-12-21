import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianRealForm
import NonlinearBKNMorphism.Geometry.Correspondence.KillingPullback

/-! Metric adaptation survives arbitrary holomorphic base change (Lemma 5.9). -/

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
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℝ V]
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
local instance killingCartesianModelRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance killingCartesianModelReal : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local instance killingCartesianSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance killingCartesianSourceReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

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


open HarmonicMetric

variable (g : FiberwiseKahlerMetric P)
local notation "g₁" => metric P p hp g

/-- A vertical vector field is Killing if its image on the original fiber is.
Any test chart for the pulled-back metric projects to one for the given metric. -/
theorem pull_killing (y : M) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ Z : FiberSections Q y, FiberKilling g (p y) (pushSections P p hp y Z) →
      FiberKilling g₁ y Z := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro Z hZ q z W k hq
  apply hZ (π₂ ∘ q) z W k
  filter_upwards [hq] with b hb
  obtain ⟨hs,hy,e,he,hJ,hW,hk⟩ := hb
  let t := q b
  let A := fiberEquiv P p hp t
  have ht : P.f t.val.2 = p y := t.property.symm.trans (congrArg p hy)
  refine ⟨(((smooth P p hp).right t).comp b hs),ht,e.trans A,?_,?_,?_,?_⟩
  · intro a
    have hd := DFunLike.congr_fun (mfderiv_comp b
      (((smooth P p hp).right t).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))) a
    exact (congrArg (Global.D E (B × V) π₂ t) (he a)).trans hd.symm
  · intro a
    exact (congrArg A (hJ a)).trans (fiberEquiv_complex P p hp t (e a))
  · refine (congrArg A hW).trans ?_
    have hz (r : C) (hr : π₁ r = y) (hc : P.f r.val.2 = p y) :
        fiberEquiv P p hp r (realVertical Q r (Z ⟨r,hr⟩)) =
          realVertical P r.val.2 (pushSections P p hp y Z ⟨r.val.2,hc⟩) := by
      obtain ⟨⟨u,x⟩,hu⟩ := r
      change u = y at hr
      subst u
      rfl
    have h := hz t hy ht
    rw [realVertical_eq,realVertical_eq] at h
    exact h
  · intro a c
    exact (hk a c).trans (congrArg (g.omegaRel.form t.val.2 (A (e a)))
      (fiberEquiv_complex P p hp t (e c)))

/-- All members of the actual pulled-back real form preserve the fiber metric. -/
theorem pullRealForm_killing (H : RealConnection B V P.f)
    {θ : AlmostHiggsField P} (d : RealFormData P θ) [PreconnectedSpace Y]
    (hhol : MDifferentiable 𝓘(ℂ,D) 𝓘(ℂ,B) p)
    (hd : ∀ s, ∀ Z ∈ d.k s, FiberKilling g s Z) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ y, ∀ Z ∈ (pullRealForm P p hp H d hhol).k y, FiberKilling g₁ y Z := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro y Z hz
  exact pull_killing P p hp g y Z (hd (p y) _ hz)

end NonlinearBKNMorphism.Subfibrations.Cartesian
