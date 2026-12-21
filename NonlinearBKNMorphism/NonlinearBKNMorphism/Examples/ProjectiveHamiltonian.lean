import NonlinearBKNMorphism.Examples.ProjectiveSubbundle
import NonlinearBKNMorphism.Geometry.Subfibrations.HamiltonianSplit

/-!
# Corollary 5.38 with individual fiber Hamiltonians

The comparison only needs Hamiltonians of the real Higgs components.
No equivariant comoment map or Hamiltonian law in a parameter is used.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner Subbundles.Projective537

universe v w z d t

variable {B V : Type} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {k : ℕ}
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × (Affine.Model k)) T] [IsManifold 𝓘(ℂ,B × (Affine.Model k)) 1 T]

namespace ImmersedFamily.Projective
open Coupling.Global Graphs.Hamiltonian Sections
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open Coupling.Global MeasureTheory MetricTensor

local instance projectiveFiberLawSource : IsManifold 𝓘(ℝ,B × (Affine.Model k)) ∞ T := Graphs.realBaseSmooth (B × (Affine.Model k)) T
local instance projectiveFiberLawBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance projectiveFiberLawBaseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open GeometricData

variable {g : FiberwiseKahlerMetric P} {R : RealConnection B V P.f}
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    (hs : SmoothConjugateField P θbar)
    {Ω : Subfibrations.TwoForm (B × V) X}
    (ind : Induces g R (fun x => bilinear (val Ω x)))
    (hΩ : SmoothTwo Ω)

local notation "I₀" => inducedJ P R
local notation "θ₀" => realHiggs P θ
local notation "A₀" => shiftedHorizontal P R θ θbar hs

variable {η : Subfibrations.TwoForm B S}
    {F : ImmersedFamily (inducedJ P R) (B × (Affine.Model k)) T} (H : F.PureLift) {l : ℝ}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)

open Subbundles Subbundles.Projective537 Affine
open scoped LinearAlgebra.Projectivization InnerProductSpace

variable [MeasurableSpace T]
    {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [MeasurableSpace (ℙ ℂ G)]
    {K : S → Gauge B E} {j : S → G →ₗᵢ[ℂ] E}
    {q : ∀ s, F.Fiber s ≃ᵐ ℙ ℂ G}

local notation "W₀" => Affine.Model k
local notation "D₀" => B × Affine.Model k
local notation "n₀" => Module.finrank ℂ B
local notation "Z₀" => F.slice_of_induces ind hΩ
local notation "J₀" => F.fiberInclusion
local notation "A₁" s => induced (K s) (j s)

namespace AffineAtlas

variable [BorelSpace T] [SecondCountableTopology T] [BorelSpace (ℙ ℂ G)]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [CompactSpace T] [T2Space T] (A : AffineAtlas K j q Ω)

include A in
/-- The raw Hamiltonian test at the real components suffices. -/
theorem split_adiabatic_of_hamiltonians
    (hh : 0 < k → FiberHamiltonian (I₀) (θ₀) (A₀) Ω)
    (hn : 0 < n₀) (hl : 0 < l) :
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω 0 (H.splitForm Ω η l)
        (H.hermitian_of_induces ind hΩ hη hl) =
      -(l ^ (n₀-1)) / ((k : ℝ) + 1) * ((n₀+k-1).choose k : ℝ) *
        Bochner.degree (wedgeVolume η hη) (unitaryFrame η hη)
          (fun s => firstChern (A₁ s) 0) := by
  let : CompactSpace S := isCompact_univ_iff.mp
    ((Set.range_eq_univ.mpr F.surj) ▸ isCompact_range (P.smooth.comp F.smooth).continuous)
  have hG := H.hermitian_of_induces ind hΩ hη hl
  have hz : SmoothTwo (0 : Subfibrations.TwoForm B S) := by
    intro n p U ho hp
    exact contDiffOn_const (c := 0)
  obtain ⟨L⟩ := PureLift.exists_orthogonalLift hη hG
  have hk : Module.finrank ℂ W₀ = k := by simp [Affine.Model]
  have he := L.combined_transgressed_degree hη hG
    (fun x v w => (ind.restricts x v w).trans (fiberHermitian_im P g x v w).symm)
    (e := verticalModel g) (θ := θ₀) (A := A₀)
    (by intro x b v; rw [shifted_unshift]; exact ind.orthogonal x b v)
    hΩ hz (Z₀) (F.slice_of_induces_hol ind hΩ) (closed_slice ind hΩ (Z₀))
    (fun h => hh (hk ▸ h))
    (bundle_continuousData P R θ θbar hs (Graphs.continuousForm_of_smooth hΩ)) hn hl
  have hd : L.transgressedDegree hη (Z₀) 0 = F.canonicalDegree ind hΩ hη 0 :=
    L.transgressedDegree_eq_intrinsic hΩ hη (Z₀) 0
  rw [he,hd,A.canonical_degree_zero ind hΩ hη hn,hk]
  ring

include A in
/-- Assumption 4.2(1) supplies the required Hamiltonians. -/
theorem split_adiabatic_of_inclusion {U : ∀ s, Set (FiberField P s)}
    (hk : HamiltonianInclusion g U) (hc : ConjugatePair U θ θbar)
    (hn : 0 < n₀) (hl : 0 < l) :
    F.exteriorDegree (θ₀) (A₀) (verticalModel g) Ω 0 (H.splitForm Ω η l)
        (H.hermitian_of_induces ind hΩ hη hl) =
      -(l ^ (n₀-1)) / ((k : ℝ) + 1) * ((n₀+k-1).choose k : ℝ) *
        Bochner.degree (wedgeVolume η hη) (unitaryFrame η hη)
          (fun s => firstChern (A₁ s) 0) :=
  A.split_adiabatic_of_hamiltonians hs ind hΩ H hη
    (fun _ => fiberHamiltonian_of_inclusion hs hk hc ind) hn hl

end AffineAtlas
end ImmersedFamily.Projective
end NonlinearBKNMorphism.Subfibrations
