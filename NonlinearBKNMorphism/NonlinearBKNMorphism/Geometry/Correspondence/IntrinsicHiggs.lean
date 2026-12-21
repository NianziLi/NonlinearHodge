import NonlinearBKNMorphism.Geometry.Correspondence.PseudoFlatCover
import NonlinearBKNMorphism.Geometry.Correspondence.IntegrableAtlas
import NonlinearBKNMorphism.Geometry.Graphs.HiggsChange

/-!
# Intrinsic pseudo-flatness for a nonlinear Higgs bundle

The quotient operator determines the atlas by involutivity. Holomorphic
commuting contractions in any realizing atlas suffice. No smoothness of
that chosen atlas beyond its defining real differentiability is needed.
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

universe u v w z

variable {B V : Type u} {F : Type*} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {H : RealConnection B V P.f} {θ : AlmostHiggsField P}
  {r : S} {x : X}

namespace PseudoFlat
open ComplexCoordinates

local instance higgsRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable {D : QuotientDbar P}

theorem of_higgs (hd : InducesDbar P H D)
    (h : BracketClosed B V (antiPlane P D))
    {T : Cover (dolbeaultJ P D).endomorphism F}
    (hθ : (realHiggs P θ).Integrable T) : PseudoFlat H θ := by
  obtain ⟨C,hC⟩ := (DolbeaultModel.cover_iff P D).mp h
  have ht : (realHiggs P θ).Integrable C := hθ.changeCover C
  have e := inducedJ_eq_dolbeault H D hd
  have hi : ∃ R : Cover (inducedJ P H).endomorphism (Model (B × V)),
      R.Smooth ∧ (realHiggs P θ).Integrable R := by
    rw [e]
    exact ⟨C,hC,ht⟩
  obtain ⟨R,hR,hf⟩ := hi
  exact of_cover R hR hf

theorem of_atlas (hd : InducesDbar P H D)
    {C : Cover (dolbeaultJ P D).endomorphism F}
    (hC : C.Smooth) (hθ : (realHiggs P θ).Integrable C) : PseudoFlat H θ :=
  of_higgs hd ((DolbeaultModel.nijenhuis_iff P D).mpr
    (C.nijenhuis_zero hC (DolbeaultModel.smooth_endomorphism P D))) hθ

end PseudoFlat
end NonlinearBKNMorphism.Graphs.Hamiltonian
