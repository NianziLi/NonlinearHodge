import NonlinearBKNMorphism.Geometry.Correspondence.WedgeDegree

/-!
# Graph operators in source dimension zero

An empty unitary frame kills the source two-form, both projection
traces and every normal operator sum. Thus each integral contributing
to the exterior degree vanishes separately.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs

open Coupling Transgression Sections Bochner MeasureTheory SmoothMorphism
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v v' w z z' j j'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}

namespace GraphChart

variable {F : SmoothMorphism P Q} {I : TotalJ P} {E : X → Type*} {n : ℕ}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    (C : GraphChart F I E n) {g : GraphMetric P Q I}

theorem exterior_empty (hn : n = 0) (x : X) (A : RealT B V x → RealT B V x → ℝ) :
    C.sourceExterior g x A = 0 := by
  subst n
  simp [sourceExterior,HermitianTwoForm.form]

section Operators

variable [∀ x, (C.tangent x).HasOrthogonalProjection]
    (K : TotalJ Q) (θ : HiggsTensor P) (η : HiggsTensor Q) (H : Horizontal P) (G : Horizontal Q)

theorem correction_empty (hn : n = 0) :
    C.higgsCorrection K θ η H G = fun _ => 0 := by
  subst n
  funext x
  simp [higgsCorrection,projectedTrace]

theorem energies_empty (hn : n = 0) (x : X) :
    Frame.prime (C.operators K θ η H G) x = 0 ∧
      Frame.doublePrime (C.operators K θ η H G) x = 0 ∧
      Frame.energy (C.operators K θ η H G) x = 0 ∧
      Frame.conjugate (C.operators K θ η H G) x = 0 := by
  subst n
  simp [Frame.prime, Frame.doublePrime, Frame.energy, Frame.conjugate]

theorem phi_empty [MeasurableSpace X] (μ : Measure X) (hn : n = 0) :
    C.phi K θ η H G μ = 0 := by
  subst n
  simp [phi,Frame.anomaly]

end Operators

variable [FiniteDimensional ℝ B] [MeasurableSpace (B × V)] [BorelSpace (B × V)]
    [MeasurableSpace X] [BorelSpace X] (u : C.IsUnitaryFor g)
    (cm : ContinuousForm (B × V) (fun x => (g.source x).realPart))

theorem wedgeIntegral_empty (hn : n = 0) (A : (x : X) → RealT B V x → RealT B V x → ℝ) :
    C.wedgeIntegral u cm A = 0 := by
  simp [wedgeIntegral,C.exterior_empty hn]

variable [∀ x, (C.tangent x).HasOrthogonalProjection]

/-- No term of the degree contributes in dimension zero. In particular
the integral in the Higgs correction is zero before division. -/
theorem wedgeDegree_empty (hn : n = 0)
    (K : TotalJ Q) (θ : HiggsTensor P) (η : HiggsTensor Q) (H : Horizontal P) (G : Horizontal Q)
    (A : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
    (D : (z : Z) → RealT B W z →ₗ[ℝ] RealT B W z →ₗ[ℝ] ℝ)
    (ζ₁ ζ₂ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ) :
    C.wedgeDegree u cm K θ η H G A D ζ₁ ζ₂ = 0 := by
  simp [wedgeDegree,C.wedgeIntegral_empty u cm hn,C.correction_empty K θ η H G hn]

end GraphChart

namespace SmoothMorphism

theorem base_zero (hn : sourceDim B V = 0) (b : B) : b = 0 := by
  by_contra hb
  let _ : Nontrivial B := ⟨b,0,hb⟩
  have hp := Module.finrank_pos (R := ℂ) (M := B)
  rw [sourceDim_eq] at hn
  omega

variable {I : TotalJ P} (g : GraphMetric P Q I) (F : SmoothMorphism P Q)

include g in
theorem tangent_zero (hn : sourceDim B V = 0) (x : X) (v : RealT B V x) : v = 0 := by
  apply (sourceModel g x).toEuclidean.injective
  ext i
  exact Fin.elim0 (Fin.cast hn i)

theorem flat_empty (hn : sourceDim B V = 0) (H : Horizontal P) (G : Horizontal Q) :
    F.IsFlat H G := by
  intro x b
  rw [base_zero hn b,map_zero,map_zero,map_zero]

include g in
theorem higgs_empty (hn : sourceDim B V = 0) (K : TotalJ Q) (θ : HiggsTensor P)
    (η : HiggsTensor Q) : F.IsHiggs I K θ η := by
  constructor
  · intro x v
    rw [tangent_zero g hn x v,map_zero,map_zero,map_zero]
  · intro x b
    rw [base_zero hn b,map_zero,map_zero,map_zero]

end SmoothMorphism
end NonlinearBKNMorphism.Graphs
