import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicCriteria
import NonlinearBKNMorphism.Geometry.Correspondence.BalancedMorphism

/-!
# Morphism correspondence from the original geometric fields

On each bundle the two curvature conditions are imposed on the manifold.
The basic forms are uniquely determined by horizontal evaluation of the
closed extensions and the original comoments. A semi-Kähler metric on
either the source or the base suffices for flat maps to be Higgs.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Coupling.Global Coupling Sections Bochner MeasureTheory SmoothMorphism
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℝ W]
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

variable {H : RealConnection B V P.f} {G : RealConnection B W Q.f}
    {g₁ : FiberwiseKahlerMetric P} {g₂ : FiberwiseKahlerMetric Q}
    {θ : AlmostHiggsField P} {η : AlmostHiggsField Q}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {ηbar : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z}
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))
    {m : FiberComoment B V P.f} {n : FiberComoment B W Q.f}
    {Ω₁ : Subfibrations.TwoForm (B × V) X} {Ω₂ : Subfibrations.TwoForm (B × W) Z}

variable [ConnectedSpace Y] [ConnectedSpace U]
    (c : ComomentGeometry g₁ H θ θbar m Ω₁)
    (d : ComomentGeometry g₂ G η ηbar n Ω₂)
    (hf₁ : Linearization.RealChart.Flat (totalConnection P H θ θbar c.conjugate))
    (hf₂ : Linearization.RealChart.Flat (totalConnection Q G η ηbar d.conjugate))
    (hg₁ : PseudoFlat H θ) (hg₂ : PseudoFlat G η)

local notation "mGraph" => bundleMetric H g₁ g₂ h

local instance geomMRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance geomMB : MeasurableSpace B := borel B
local instance geomMV : MeasurableSpace V := borel V
local instance geomMS : MeasurableSpace S := borel S
local instance geomMX : MeasurableSpace X := borel X
local instance geomMBB : BorelSpace B := ⟨rfl⟩
local instance geomMBV : BorelSpace V := ⟨rfl⟩
local instance geomMBS : BorelSpace S := ⟨rfl⟩
local instance geomMBX : BorelSpace X := ⟨rfl⟩

variable [CompactSpace X]
    (cont : ContinuousForm (B × V) (fun x => (h x).fundamentalForm))

local notation "I₁" => inducedJ P H
local notation "I₂" => inducedJ Q G
local notation "T₁" => realHiggs P θ
local notation "T₂" => realHiggs Q η
local notation "D₁" => shiftedHorizontal P H θ θbar c.conjugate
local notation "D₂" => shiftedHorizontal Q G η ηbar d.conjugate
local notation "basic" => (fun (ζ : Subfibrations.TwoForm B S) s => bilinear (Global.val ζ s))

local notation "μ" => sourceVolume H h cont

namespace ComomentGeometry

set_option maxHeartbeats 1100000

include hf₁ hf₂ hg₁ hg₂ in
/-- Theorem 1.12 and the variant of Remark 6.11. The degree metric
may be any continuous Hermitian metric on the source. -/
theorem morphisms (hb : EitherBalance (P := P) H) :
    ∃! z : Subfibrations.TwoForm B S × Subfibrations.TwoForm B S,
      (Subfibrations.SmoothTwo z.1 ∧ Subfibrations.ClosedTwo z.1 ∧
        BaseCorrection (P := P) H m Ω₁ z.1) ∧
      (Subfibrations.SmoothTwo z.2 ∧ Subfibrations.ClosedTwo z.2 ∧
        BaseCorrection (P := Q) G n Ω₂ z.2) ∧
      ∀ F : SmoothMorphism P Q, ∀ hf : F.FiberwiseHolomorphic,
      let C := F.unitaryChart mGraph hf
      let δ := C.wedgeDegree (F.unitaryChart_isUnitaryFor mGraph hf) (continuous_sourceMetric H h cont)
        I₂ T₁ T₂ D₁ D₂ (fun x => bilinear (Global.val Ω₁ x)) (fun z => bilinear (Global.val Ω₂ z))
          (basic z.1) (basic z.2)
      ((∫ x, Frame.prime (C.operators I₂ T₁ T₂ D₁ D₂) x ∂μ) -
        (∫ x, Frame.doublePrime (C.operators I₂ T₁ T₂ D₁ D₂) x ∂μ) =
        sourceDim B V * δ) ∧
      (F.IsFlat D₁ D₂ → δ = 0 ∧ F.IsHiggs I₁ I₂ T₁ T₂) ∧
      (F.IsHiggs I₁ I₂ T₁ T₂ → 0 ≤ δ ∧ (F.IsFlat D₁ D₂ ↔ δ = 0)) := by
  obtain ⟨z,⟨⟨s₁,r₁⟩,⟨s₂,r₂⟩,⟨k₁,k₂⟩,_,_,en⟩,_⟩ :=
    UnifiedCharts.correspondence_of_either h (c.unified hf₁ hg₁) (d.unified hf₂ hg₂)
      c.induces d.induces c.smooth d.smooth c.closed d.closed cont hb
  have e₁ := (c.corrected_iff hf₁ hg₁ z.1).mp r₁
  have e₂ := (d.corrected_iff hf₂ hg₂ z.2).mp r₂
  exact ⟨z,⟨⟨s₁,k₁,e₁⟩,⟨s₂,k₂,e₂⟩,en⟩,fun y hy =>
    Prod.ext (hy.1.2.2.unique e₁) (hy.2.1.2.2.unique e₂)⟩

end ComomentGeometry
end NonlinearBKNMorphism.Graphs.Hamiltonian
