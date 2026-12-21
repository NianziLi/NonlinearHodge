import NonlinearBKNMorphism.Geometry.HarmonicMetric.ConnectionTwo
import NonlinearBKNMorphism.Geometry.Correspondence.FiberAction

/-!
# The Hamiltonian equation for a relative form

Both inputs of the two-form in the Hamiltonian equation are vertical.
The equation can be tested directly on the fibers and is independent
of the connection and of any extension of the fiberwise form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling Sections Bochner MeasureTheory SmoothMorphism
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global

universe u v w z



variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

variable {g : FiberwiseKahlerMetric P} {H : RealConnection B V P.f}
    {m : FiberComoment B V P.f}

def verticalField (m : FiberComoment B V P.f)
    {A : (x : X) → TangentSpace 𝓘(ℝ,B × V) x} {r : S} (hA : m.Admissible A r)
    (x : X) (hx : P.f x ∈ (chartAt B r).source) : verticalSpace B V P.f x :=
  ⟨A x,m.vertical _ _ (hA x hx).2 ⟨x,rfl⟩⟩

def RelativeLaw (g : FiberwiseKahlerMetric P) (m : FiberComoment B V P.f) : Prop :=
  ∀ r A (hA : m.Admissible A r) x (hx : P.f x ∈ (chartAt B r).source),
    ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,ℝ) ∞ (m.value A) x ∧
      ∀ v : verticalSpace B V P.f x,
        D (B × V) ℝ (m.value A) x v.val =
          -g.omegaRel.form x (verticalField m hA x hx) v

theorem relativeLaw_iff {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g H (fun x => bilinear (Global.val Ω x))) :
    RelativeLaw g m ↔ m.HamiltonianLaw Ω := by
  constructor
  · intro h r A hA x hx
    refine ⟨(h r A hA x hx).1,fun v hv => ?_⟩
    exact ((h r A hA x hx).2 ⟨v,hv⟩).trans
      (congrArg Neg.neg (ind.restricts x (verticalField m hA x hx) ⟨v,hv⟩).symm)
  · intro h r A hA x hx
    refine ⟨(h r A hA x hx).1,fun v => ?_⟩
    exact ((h r A hA x hx).2 v.val v.property).trans
      (congrArg Neg.neg (ind.restricts x (verticalField m hA x hx) v))

theorem RelativeLaw.canonical (h : RelativeLaw g m) (H : RealConnection B V P.f) :
    m.HamiltonianLaw (connectionTwo g H) :=
  (relativeLaw_iff (connectionTwo_induces g H)).mp h

end NonlinearBKNMorphism.Graphs.Hamiltonian
