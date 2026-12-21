import NonlinearBKNMorphism.Geometry.Correspondence.HarmonicCharts
import NonlinearBKNMorphism.Geometry.Correspondence.RelativeAnomaly

/-!
# Morphisms from the harmonic equations in geometric charts

The coordinate tensors give the flat and Higgs equations for the
induced operators. The comoment of curvature gives closed coupling
forms with zero correction. For other inducing forms on connected
fibers the basic correction is determined by the same comoment.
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

universe u v v' w z z'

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
    [NormedAddCommGroup R] [NormedSpace ℂ R] [Nontrivial R] [FiniteDimensional ℂ R]
    [NormedAddCommGroup T] [NormedSpace ℂ T] [Nontrivial T] [FiniteDimensional ℂ T]
    {U₁ : X → TopologicalSpace.Opens (B × R)} {U₂ : Z → TopologicalSpace.Opens (B × T)}
    {ι : X → Type*} {κ : Z → Type*}
    {H : RealConnection B V P.f} {G : RealConnection B W Q.f}
    {g₁ : FiberwiseKahlerMetric P} {g₂ : FiberwiseKahlerMetric Q}
    {θ : AlmostHiggsField P} {η : AlmostHiggsField Q}
    {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {ηbar : (z : Z) → antiSpace B →ₗ[ℂ] Q.T10 z}
    (F : SmoothMorphism P Q) (hf : F.FiberwiseHolomorphic)
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))
    (c : HarmonicCharts g₁ H θ θbar U₁ ι)
    (d : HarmonicCharts g₂ G η ηbar U₂ κ)
    {Ω₁ : Subfibrations.TwoForm (B × V) X} {Ω₂ : Subfibrations.TwoForm (B × W) Z}
    [FiniteDimensional ℝ B]
    (ind₁ : Induces g₁ H (fun x => bilinear (Global.val Ω₁ x)))
    (ind₂ : Induces g₂ G (fun z => bilinear (Global.val Ω₂ z)))
    [MeasurableSpace X] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (smooth₁ : Subfibrations.SmoothTwo Ω₁) (smooth₂ : Subfibrations.SmoothTwo Ω₂)
    (closed₁ : Subfibrations.ClosedTwo Ω₁) (closed₂ : Subfibrations.ClosedTwo Ω₂)


local notation "mGraph" => bundleMetric H g₁ g₂ h
open Coupling.Global

variable [BorelSpace X] [CompactSpace X] [Nonempty S]
    (reg : SourcePower.Regular H h)
    (power : ClosedPowerOn (SourcePower.fundamental H h) (sourceDim B V - 1))

local notation "I₁" => inducedJ P H
local notation "I₂" => inducedJ Q G
local notation "T₁" => realHiggs P θ
local notation "T₂" => realHiggs Q η
local notation "D₁" => shiftedHorizontal P H θ θbar c.conjugate
local notation "D₂" => shiftedHorizontal Q G η ηbar d.conjugate
local notation "ω₁" => (fun x => bilinear (Global.val Ω₁ x))
local notation "ω₂" => (fun z => bilinear (Global.val Ω₂ z))
local notation "basic" => (fun (ζ : Subfibrations.TwoForm B S) s => bilinear (Global.val ζ s))

local notation "cont" => SourcePower.Regular.continuous H h reg
local notation "μ" => sourceVolume H h cont


attribute [local instance] chartsModule chartsTower
set_option maxHeartbeats 1000000
namespace HarmonicCharts

local notation "CC" => (F.unitaryChart mGraph hf)

include power c d in
/-- The anomaly and the flat implication of Theorem 6.10(ii). -/
theorem anomaly [Nonempty Y] (hn : 0 < sourceDim B V) :
    ((∫ x, Frame.conjugate ((CC).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) -
      (∫ x, Frame.energy ((CC).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) =
        -(CC).phi I₂ T₁ T₂ D₁ D₂ μ) ∧
    (F.IsHiggs I₁ I₂ T₁ T₂ → (CC).phi I₂ T₁ T₂ D₁ D₂ μ = 0) ∧
    (F.IsFlat D₁ D₂ → F.IsHiggs I₁ I₂ T₁ T₂ ∧ (CC).phi I₂ T₁ T₂ D₁ D₂ μ = 0) := by
  exact relative_anomaly F hf h c.presentation d.presentation c.conjugate d.conjugate
    c.flat c.higgs d.flat d.higgs reg power c.vertical d.vertical
    c.parallel d.parallel c.preserves d.preserves
    c.action.toFiberAction d.action.toFiberAction hn

include power smooth₁ smooth₂ closed₁ closed₂ ind₁ ind₂ in
/-- Theorem 1.12 for the given closed inducing forms. -/
theorem correspondence [ConnectedSpace Y] [ConnectedSpace U]
    (hn : 0 < sourceDim B V) :
    ∃! z : Subfibrations.TwoForm B S × Subfibrations.TwoForm B S,
      (Subfibrations.SmoothTwo z.1 ∧ Corrected c.presentation Ω₁ z.1) ∧
      (Subfibrations.SmoothTwo z.2 ∧ Corrected d.presentation Ω₂ z.2) ∧
      (Subfibrations.ClosedTwo z.1 ∧ Subfibrations.ClosedTwo z.2) ∧
      ∀ F : SmoothMorphism P Q, ∀ hf : F.FiberwiseHolomorphic,
      let C := F.unitaryChart mGraph hf
      let δ := C.wedgeDegree (F.unitaryChart_isUnitaryFor mGraph hf) (continuous_sourceMetric H h cont)
        I₂ T₁ T₂ D₁ D₂ ω₁ ω₂ (basic z.1) (basic z.2)
      ((∫ x, Frame.prime (C.operators I₂ T₁ T₂ D₁ D₂) x ∂μ) -
        (∫ x, Frame.doublePrime (C.operators I₂ T₁ T₂ D₁ D₂) x ∂μ) =
        sourceDim B V * δ) ∧
      (F.IsFlat D₁ D₂ → δ = 0 ∧ F.IsHiggs I₁ I₂ T₁ T₂) ∧
      (F.IsHiggs I₁ I₂ T₁ T₂ → 0 ≤ δ ∧ (F.IsFlat D₁ D₂ ↔ δ = 0)) := by
  exact semiKahler_hodge h c.presentation d.presentation c.conjugate d.conjugate ind₁ ind₂
    c.flat c.higgs d.flat d.higgs smooth₁ smooth₂ closed₁ closed₂ reg power
    ((relativeLaw_iff ind₁).mp c.vertical) ((relativeLaw_iff ind₂).mp d.vertical)
    c.parallel d.parallel c.action d.action hn

/-- With the two coupling forms the degree needs no correction.
The map and its inverse leave the original smooth map unchanged. -/
def flatEquiv [Nonempty Y] (hn : 0 < sourceDim B V) :
    {F : SmoothMorphism P Q // F.FiberwiseHolomorphic ∧ F.IsFlat D₁ D₂} ≃
    {F : SmoothMorphism P Q // HiggsOfZeroWedgeDegree (Ω₁ := c.coupling) (Ω₂ := d.coupling)
      (g₁ := g₁) (g₂ := g₂) (θ := θ) (η := η) (G := G) F h c.conjugate d.conjugate reg} :=
  semiKahlerDegreeZeroEquiv h c.presentation d.presentation c.conjugate d.conjugate c.induces d.induces
    c.flat c.higgs d.flat d.higgs c.smooth d.smooth reg power c.law d.law
    c.parallel d.parallel c.preserves d.preserves
    c.action.toFiberAction d.action.toFiberAction c.corrected d.corrected hn

end HarmonicCharts
end NonlinearBKNMorphism.Graphs.Hamiltonian
