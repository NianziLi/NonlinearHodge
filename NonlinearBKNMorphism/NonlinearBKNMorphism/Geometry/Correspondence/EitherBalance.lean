import NonlinearBKNMorphism.Geometry.Correspondence.MorphismAll
import NonlinearBKNMorphism.Geometry.Correspondence.ZeroExterior

/-!
# Flat morphisms when the source or the base is semi-Kähler

For a zero-dimensional base every tangent vector of the source lies
in the vertical kernel. The positive-dimensional case of Remark 6.11
uses the vertical comoment equations. Both arguments leave the target
and its fibers unrestricted by compactness.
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

variable {R T : Type u}
    [NormedAddCommGroup R] [NormedSpace ℂ R]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    {H : RealConnection B V P.f} {G : RealConnection B W Q.f}
    {g₁ : FiberwiseKahlerMetric P} {g₂ : FiberwiseKahlerMetric Q}
    {θ : AlmostHiggsField P} {η : AlmostHiggsField Q}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {ηbar : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z}
    (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))
    (c : UnifiedCharts.{u,v,w,z,j} g₁ H θ θbar R)
    (d : UnifiedCharts.{u,v',w,z',j'} g₂ G η ηbar T)

local instance eitherRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance eitherB : MeasurableSpace B := borel B
local instance eitherV : MeasurableSpace V := borel V
local instance eitherS : MeasurableSpace S := borel S
local instance eitherX : MeasurableSpace X := borel X
local instance eitherBB : BorelSpace B := ⟨rfl⟩
local instance eitherBV : BorelSpace V := ⟨rfl⟩
local instance eitherBS : BorelSpace S := ⟨rfl⟩
local instance eitherBX : BorelSpace X := ⟨rfl⟩

local notation "I₁" => inducedJ P H
local notation "I₂" => inducedJ Q G
local notation "T₁" => realHiggs P θ
local notation "T₂" => realHiggs Q η
local notation "D₁" => shiftedHorizontal P H θ θbar c.conjugate
local notation "D₂" => shiftedHorizontal Q G η ηbar d.conjugate
open Bochner.ProductCoordinates

include hf in
/-- In base dimension zero even the harmonic equations are unnecessary. -/
theorem over_zero_base (hn : Module.finrank ℂ B = 0)
    (I : TotalJ P) (K : TotalJ Q) (A : HiggsTensor P) (D : HiggsTensor Q)
    (J : Horizontal P) (L : Horizontal Q) :
    F.IsFlat J L ∧ F.IsHiggs I K A D := by
  refine ⟨?_,?_,?_⟩
  · intro x b
    rw [empty_vector hn b,map_zero,map_zero,map_zero]
  · intro x v
    let a : verticalSpace B V P.f x := ⟨v,empty_vector hn _⟩
    change F.d x (I.J x a.val) = K.J (F.map x) (F.d x a.val)
    rw [I.vertical,← F.dv_val,← F.dv_val,K.vertical,hf x a]
  · intro x b
    rw [empty_vector hn b,map_zero,map_zero,map_zero]

/-- The two alternatives in Theorem 6.10(ii) and Remark 6.11. -/
def EitherBalance (H : RealConnection B V P.f) : Prop :=
    (∃ h : (x : X) → Hermitian _ ((inducedJ P H).J x),
      SourcePower.Regular H h ∧
      ClosedPowerOn (SourcePower.fundamental H h) (sourceDim B V - 1)) ∨
    (∃ ωS : Subfibrations.TwoForm B S,
      Subfibrations.Hermitian (baseComplex B S) ωS ∧
      ClosedPowerOn ωS (Module.finrank ℂ B - 1))

namespace UnifiedCharts

variable [CompactSpace X]

include hf c d in
/-- Remark 6.11, including a zero-dimensional base and arbitrary fibers. -/
theorem flat_to_higgs_on_base (ωS : Subfibrations.TwoForm B S)
    (hS : Subfibrations.Hermitian (baseComplex B S) ωS)
    (hd : ClosedPowerOn ωS (Module.finrank ℂ B - 1))
    (hF : F.IsFlat D₁ D₂) : F.IsHiggs I₁ I₂ T₁ T₂ := by
  by_cases hn : 0 < Module.finrank ℂ B
  · let _ : CompactSpace S := compact_base P
    exact base_flat_to_higgs F hf c.presentation d.presentation c.conjugate d.conjugate
      c.flat c.higgs d.flat d.higgs c.vertical d.vertical c.parallel d.parallel
      c.preserves d.preserves c.action.toFiberAction d.action.toFiberAction ωS hS hn hd hF
  exact (over_zero_base F hf (Nat.eq_zero_of_not_pos hn) I₁ I₂ T₁ T₂ D₁ D₂).2

include hf c d in
theorem flat_to_higgs_on_source (reg : SourcePower.Regular H h)
    (hd : ClosedPowerOn (SourcePower.fundamental H h) (sourceDim B V - 1))
    (hF : F.IsFlat D₁ D₂) : F.IsHiggs I₁ I₂ T₁ T₂ := by
  cases isEmpty_or_nonempty S with
  | inl e => exact ⟨fun x => isEmptyElim (P.f x),fun x => isEmptyElim (P.f x)⟩
  | inr e =>
    let _ : Nonempty Y := nonempty_fiber P
    exact ((anomalyAll F hf h c d reg hd).2.2 hF).1

include hf c d in
theorem flat_to_higgs (hb : EitherBalance (P := P) H)
    (hF : F.IsFlat D₁ D₂) : F.IsHiggs I₁ I₂ T₁ T₂ := by
  rcases hb with ⟨h,reg,hd⟩ | ⟨ωS,hS,hd⟩
  · exact flat_to_higgs_on_source F hf h c d reg hd hF
  · exact flat_to_higgs_on_base F hf c d ωS hS hd hF

end UnifiedCharts
end NonlinearBKNMorphism.Graphs.Hamiltonian
