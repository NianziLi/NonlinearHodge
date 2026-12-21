import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicCriteria
import NonlinearBKNMorphism.Geometry.Correspondence.IntrinsicOperators
import NonlinearBKNMorphism.Geometry.Correspondence.BalancedMorphism
import NonlinearBKNMorphism.Geometry.Correspondence.ProperFlatMorphism

/-!
# Independent integral identities for morphisms

The degree calculation requires the closed extensions. The anomaly
calculation uses parallelism of the comoments. In both cases curvature
conditions are imposed on the manifold before any coordinates are chosen.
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


local instance separateRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance separateB : MeasurableSpace B := borel B
local instance separateV : MeasurableSpace V := borel V
local instance separateS : MeasurableSpace S := borel S
local instance separateX : MeasurableSpace X := borel X
local instance separateBB : BorelSpace B := ⟨rfl⟩
local instance separateBV : BorelSpace V := ⟨rfl⟩
local instance separateBS : BorelSpace S := ⟨rfl⟩
local instance separateBX : BorelSpace X := ⟨rfl⟩


variable [CompactSpace X]

local notation "mGraph" => bundleMetric H g₁ g₂ h
set_option maxHeartbeats 900000

namespace StableOperators

variable [ConnectedSpace Y] [ConnectedSpace U]
    (c : StableOperators g₁ H θ θbar m)
    (d : StableOperators g₂ G η ηbar n)
    (ind₁ : Induces g₁ H (fun x => bilinear (Global.val Ω₁ x)))
    (ind₂ : Induces g₂ G (fun z => bilinear (Global.val Ω₂ z)))
    (smooth₁ : Subfibrations.SmoothTwo Ω₁) (smooth₂ : Subfibrations.SmoothTwo Ω₂)
    (closed₁ : Subfibrations.ClosedTwo Ω₁) (closed₂ : Subfibrations.ClosedTwo Ω₂)
    (cont : ContinuousForm (B × V) (fun x => (h x).fundamentalForm))

local notation "I₁" => inducedJ P H
local notation "I₂" => inducedJ Q G
local notation "T₁" => realHiggs P θ
local notation "T₂" => realHiggs Q η
local notation "D₁" => shiftedHorizontal P H θ θbar c.conjugate
local notation "D₂" => shiftedHorizontal Q G η ηbar d.conjugate

local notation "basic" => (fun (ζ : Subfibrations.TwoForm B S) s => bilinear (Global.val ζ s))
local notation "μ" => sourceVolume H h cont

include ind₁ ind₂ smooth₁ smooth₂ closed₁ closed₂ in
/-- Theorem 6.10(i), without a parallel comoment or a semi-Kähler metric. -/
theorem energy :
    ∃! z : Subfibrations.TwoForm B S × Subfibrations.TwoForm B S,
      (Subfibrations.SmoothTwo z.1 ∧
        BaseCorrection (P := P) H m Ω₁ z.1) ∧
      (Subfibrations.SmoothTwo z.2 ∧
        BaseCorrection (P := Q) G n Ω₂ z.2) ∧
      ∀ F : SmoothMorphism P Q, ∀ hf : F.FiberwiseHolomorphic,
      let C := F.unitaryChart mGraph hf
      let δ := C.wedgeDegree (F.unitaryChart_isUnitaryFor mGraph hf) (continuous_sourceMetric H h cont)
        I₂ T₁ T₂ D₁ D₂ (fun x => bilinear (Global.val Ω₁ x)) (fun z => bilinear (Global.val Ω₂ z))
          (basic z.1) (basic z.2)
      ((∫ x, Frame.prime (C.operators I₂ T₁ T₂ D₁ D₂) x ∂μ) -
        (∫ x, Frame.doublePrime (C.operators I₂ T₁ T₂ D₁ D₂) x ∂μ) =
        sourceDim B V * δ) ∧
      (F.IsFlat D₁ D₂ → δ = 0) ∧
      (F.IsHiggs I₁ I₂ T₁ T₂ → 0 ≤ δ ∧ (F.IsFlat D₁ D₂ ↔ δ = 0)) := by
  obtain ⟨z,⟨⟨s₁,r₁⟩,⟨s₂,r₂⟩,en⟩,_⟩ := DegreeCharts.energy h c.degree d.degree
    ind₁ ind₂ smooth₁ smooth₂ closed₁ closed₂ cont
  have e₁ := (c.corrected_iff z.1).mp r₁
  have e₂ := (d.corrected_iff z.2).mp r₂
  exact ⟨z,⟨⟨s₁,e₁⟩,⟨s₂,e₂⟩,en⟩,fun y hy =>
    Prod.ext (hy.1.2.unique e₁) (hy.2.1.2.unique e₂)⟩

end StableOperators

namespace ParallelOperators

variable [PreconnectedSpace Y] [PreconnectedSpace U]
    (c : ParallelOperators g₁ H θ θbar m)
    (d : ParallelOperators g₂ G η ηbar n)
    (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)

local notation "I₁" => inducedJ P H
local notation "I₂" => inducedJ Q G
local notation "T₁" => realHiggs P θ
local notation "T₂" => realHiggs Q η
local notation "D₁" => shiftedHorizontal P H θ θbar c.conjugate
local notation "D₂" => shiftedHorizontal Q G η ηbar d.conjugate

include c d hf in
/-- The flat-to-Higgs implication of Theorem 6.10(ii) and Remark 6.11. -/
theorem flat_to_higgs (hb : EitherBalance (P := P) H) (hF : F.IsFlat D₁ D₂) :
    F.IsHiggs I₁ I₂ T₁ T₂ :=
  UnifiedCharts.flat_to_higgs F hf c.unified d.unified hb hF

local notation "CC" => F.unitaryChart mGraph hf
variable (reg : SourcePower.Regular H h)
    (power : ClosedPowerOn (SourcePower.fundamental H h) (sourceDim B V - 1))
local notation "μ" => sourceVolume H h (SourcePower.Regular.continuous H h reg)

include c d hf power in
/-- Theorem 6.10(ii), without closed extensions of the relative metrics. -/
theorem anomaly :
    ((∫ x, Frame.conjugate ((CC).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) -
      (∫ x, Frame.energy ((CC).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) =
        -(CC).phi I₂ T₁ T₂ D₁ D₂ μ) ∧
    (F.IsHiggs I₁ I₂ T₁ T₂ → (CC).phi I₂ T₁ T₂ D₁ D₂ μ = 0) ∧
    (F.IsFlat D₁ D₂ → F.IsHiggs I₁ I₂ T₁ T₂ ∧ (CC).phi I₂ T₁ T₂ D₁ D₂ μ = 0) := by
  exact UnifiedCharts.anomaly_of_source_balance F hf h c.unified d.unified reg power

end ParallelOperators
end NonlinearBKNMorphism.Graphs.Hamiltonian
