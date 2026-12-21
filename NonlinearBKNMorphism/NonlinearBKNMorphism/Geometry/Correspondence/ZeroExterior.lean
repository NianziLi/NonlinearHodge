import NonlinearBKNMorphism.Geometry.Correspondence.UnifiedFamilies

/-!
# Degrees on zero-dimensional sources

The exterior representative of a two-form on an empty frame is zero.
Both holomorphic lifts and immersed families then have zero degree, and
their flatness and Higgs equations hold on every source tangent.
-/

noncomputable section
namespace NonlinearBKNMorphism

open Graphs Graphs.Hamiltonian Coupling Sections TopologicalSpace Global MeasureTheory Bochner
open scoped Topology
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z t d

namespace Bochner

variable {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D]

theorem exterior_empty {n : ℕ} (hn : n = 0) (f : Module.Basis (Fin n) ℂ D)
    (A : D → D → ℝ) : exterior f A = 0 := by
  subst n
  simp [exterior,HermitianTwoForm.form]

variable [FiniteDimensional ℂ D] {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    [IsManifold 𝓘(ℂ,D) 1 T] [SecondCountableTopology T]
    [MeasurableSpace D] [BorelSpace D] [MeasurableSpace T] [BorelSpace T]

theorem wedgeDegree_empty (h : Module.finrank ℂ D = 0)
    (ωT : Subfibrations.TwoForm D T) (hωT : Subfibrations.Hermitian (baseComplex D T) ωT)
    (A : T → D → D → ℝ) : wedgeDegree ωT hωT A = 0 := by
  simp [wedgeDegree,exterior_empty h]

omit [IsScalarTower ℝ ℂ D] [NormedSpace ℝ D] [MeasurableSpace D] [BorelSpace D] in
theorem empty_vector (h : Module.finrank ℂ D = 0) (v : D) : v = 0 := by
  by_contra hv
  let _ : Nontrivial D := ⟨v,0,hv⟩
  exact (ne_of_gt (Module.finrank_pos (R := ℂ) (M := D))) h

end Bochner

namespace Subfibrations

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
    [IsScalarTower ℝ ℂ D] [FiniteDimensional ℂ D]
    {T : Type t} [TopologicalSpace T] [ChartedSpace D T]
    {I : TotalJ P}

omit [IsScalarTower ℝ ℂ D] in
theorem HolomorphicLift.empty (F : HolomorphicLift I D T) (h : Module.finrank ℂ D = 0)
    (θ : HiggsTensor P) (H : Horizontal P) : F.IsFlat H ∧ F.IsHiggs θ := by
  constructor <;> intro x v <;> simp [empty_vector h v]

omit [IsScalarTower ℝ ℂ D] in
theorem ImmersedFamily.empty (F : ImmersedFamily I D T) (h : Module.finrank ℂ D = 0)
    (θ : HiggsTensor P) (H : Horizontal P) : F.IsFlat H ∧ F.IsHiggs θ := by
  have hz (x : T) : F.InFiber x 0 := ⟨0,map_zero _,map_zero _⟩
  constructor <;> intro x v <;> simp [empty_vector h v,hz]

variable [IsManifold 𝓘(ℂ,D) 1 T] [SecondCountableTopology T]
    [MeasurableSpace D] [BorelSpace D] [MeasurableSpace T] [BorelSpace T]

theorem HolomorphicLift.exterior_empty (F : HolomorphicLift I D T) (h : Module.finrank ℂ D = 0)
    (Ω : Subfibrations.TwoForm (B × V) X) (ζ : Subfibrations.TwoForm B S) (ωT : Subfibrations.TwoForm D T)
    (hωT : Subfibrations.Hermitian (baseComplex D T) ωT) :
    F.exteriorDegree Ω ζ ωT hωT = 0 :=
  wedgeDegree_empty h ωT hωT _

theorem ImmersedFamily.exterior_empty (F : ImmersedFamily I D T) (h : Module.finrank ℂ D = 0)
    (θ : HiggsTensor P) (H : Horizontal P)
    {m : (x : X) → Graphs.Hermitian _ (P.J x)}
    (e : (x : X) → Graphs.Hermitian.Model (m x) (SmoothMorphism.firstDim P x))
    (Ω : Subfibrations.TwoForm (B × V) X) (ζ : Subfibrations.TwoForm B S) (ωT : Subfibrations.TwoForm D T)
    (hωT : Subfibrations.Hermitian (baseComplex D T) ωT) :
    F.exteriorDegree θ H e Ω ζ ωT hωT = 0 :=
  wedgeDegree_empty h ωT hωT _

end Subfibrations
end NonlinearBKNMorphism
