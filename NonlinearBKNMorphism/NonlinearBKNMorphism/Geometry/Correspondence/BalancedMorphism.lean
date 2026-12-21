import NonlinearBKNMorphism.Geometry.Correspondence.ComomentCriteria
import NonlinearBKNMorphism.Geometry.Correspondence.EitherBalance
import NonlinearBKNMorphism.Geometry.Correspondence.HermitianMorphism

/-!
# Degree of a morphism with a separate semi-Kähler metric

The balancing form on the source or base only enters the implication
from flat to Higgs. The degree can then be computed in any continuous
Hermitian metric on the source. Its two corrections come from the
section identities on the two factors.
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
    (h : (x : X) → Hermitian _ ((inducedJ P H).J x))
    (c : UnifiedCharts.{u,v,w,z,j} g₁ H θ θbar R)
    (d : UnifiedCharts.{u,v',w,z',j'} g₂ G η ηbar T)
    {Ω₁ : Subfibrations.TwoForm (B × V) X} {Ω₂ : Subfibrations.TwoForm (B × W) Z}
    (ind₁ : Induces g₁ H (fun x => bilinear (Global.val Ω₁ x)))
    (ind₂ : Induces g₂ G (fun z => bilinear (Global.val Ω₂ z)))
    (smooth₁ : Subfibrations.SmoothTwo Ω₁) (smooth₂ : Subfibrations.SmoothTwo Ω₂)
    (closed₁ : Subfibrations.ClosedTwo Ω₁) (closed₂ : Subfibrations.ClosedTwo Ω₂)

local notation "mGraph" => bundleMetric H g₁ g₂ h
open Coupling.Global

local instance bmRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance bmB : MeasurableSpace B := borel B
local instance bmV : MeasurableSpace V := borel V
local instance bmS : MeasurableSpace S := borel S
local instance bmX : MeasurableSpace X := borel X
local instance bmBB : BorelSpace B := ⟨rfl⟩
local instance bmBV : BorelSpace V := ⟨rfl⟩
local instance bmBS : BorelSpace S := ⟨rfl⟩
local instance bmBX : BorelSpace X := ⟨rfl⟩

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

namespace UnifiedCharts

/-- The same corrected forms apply to all fiberwise holomorphic maps. -/
def MorphismEnergy (Ω₁ : Subfibrations.TwoForm (B × V) X) (Ω₂ : Subfibrations.TwoForm (B × W) Z)
    (z : Subfibrations.TwoForm B S × Subfibrations.TwoForm B S) : Prop :=
  ∀ F : SmoothMorphism P Q, ∀ hf : F.FiberwiseHolomorphic,
  let C := F.unitaryChart mGraph hf
  let δ := C.wedgeDegree (F.unitaryChart_isUnitaryFor mGraph hf) (continuous_sourceMetric H h cont)
    I₂ T₁ T₂ D₁ D₂ (fun x => bilinear (Global.val Ω₁ x)) (fun z => bilinear (Global.val Ω₂ z))
      (basic z.1) (basic z.2)
  ((∫ x, Frame.prime (C.operators I₂ T₁ T₂ D₁ D₂) x ∂μ) -
    (∫ x, Frame.doublePrime (C.operators I₂ T₁ T₂ D₁ D₂) x ∂μ) =
    sourceDim B V * δ) ∧
  (F.IsFlat D₁ D₂ → δ = 0 ∧ F.IsHiggs I₁ I₂ T₁ T₂) ∧
  (F.IsHiggs I₁ I₂ T₁ T₂ → 0 ≤ δ ∧ (F.IsFlat D₁ D₂ ↔ δ = 0))

include smooth₁ smooth₂ closed₁ closed₂ ind₁ ind₂ in
theorem correspondence_of_either [ConnectedSpace Y] [ConnectedSpace U]
    (hb : EitherBalance (P := P) H) :
    ∃! z : Subfibrations.TwoForm B S × Subfibrations.TwoForm B S,
      (Subfibrations.SmoothTwo z.1 ∧ Corrected c.presentation Ω₁ z.1) ∧
      (Subfibrations.SmoothTwo z.2 ∧ Corrected d.presentation Ω₂ z.2) ∧
      (Subfibrations.ClosedTwo z.1 ∧ Subfibrations.ClosedTwo z.2) ∧
      c.sectionAction.Identities Ω₁ z.1 ∧ d.sectionAction.Identities Ω₂ z.2 ∧
      MorphismEnergy h c d cont Ω₁ Ω₂ z := by
  obtain ⟨w₁,⟨a₁,b₁,h₁,id₁⟩,_⟩ :=
    c.sectionAction.identities c.vertical c.parallel ind₁ smooth₁ closed₁
  obtain ⟨w₂,⟨a₂,b₂,h₂,id₂⟩,_⟩ :=
    d.sectionAction.identities d.vertical d.parallel ind₂ smooth₂ closed₂
  refine ⟨(w₁,w₂),⟨⟨a₁,h₁⟩,⟨a₂,h₂⟩,⟨b₁,b₂⟩,id₁,id₂,?_⟩,
    fun z hz => Prod.ext (c.same_correction hz.1.2 h₁) (d.same_correction hz.2.1.2 h₂)⟩
  obtain ⟨z,⟨hz,hw,eq⟩,_⟩ := DegreeCharts.energy h (DegreeCharts.of_unified c)
    (DegreeCharts.of_unified d) ind₁ ind₂ smooth₁ smooth₂ closed₁ closed₂ cont
  have he : z = (w₁,w₂) := Prod.ext (c.same_correction hz.2 h₁) (d.same_correction hw.2 h₂)
  rw [he] at eq
  intro F hf
  have r := eq F hf
  exact ⟨r.1,fun hF => ⟨r.2.1 hF,flat_to_higgs F hf c d hb hF⟩,r.2.2⟩

end UnifiedCharts
end NonlinearBKNMorphism.Graphs.Hamiltonian
