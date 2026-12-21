import NonlinearBKNMorphism.Geometry.Correspondence.EitherBalance
import NonlinearBKNMorphism.Geometry.Correspondence.ProperAxes

/-!
# Morphisms from a compact source with the normalized comoment

For the flat implication the source contributes just its fiber
Kähler form, its compatible connection, and the holomorphic and
Hamiltonian axis conditions. The target can be noncompact.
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

local instance compactMorRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance compactMorB : MeasurableSpace B := borel B
local instance compactMorV : MeasurableSpace V := borel V
local instance compactMorS : MeasurableSpace S := borel S
local instance compactMorX : MeasurableSpace X := borel X
local instance compactMorBB : BorelSpace B := ⟨rfl⟩
local instance compactMorBV : BorelSpace V := ⟨rfl⟩
local instance compactMorBS : BorelSpace S := ⟨rfl⟩
local instance compactMorBX : BorelSpace X := ⟨rfl⟩

local notation "I₁" => inducedJ P H
local notation "I₂" => inducedJ Q G
local notation "T₁" => realHiggs P θ
local notation "T₂" => realHiggs Q η
local notation "D₁" => shiftedHorizontal P H θ θbar c.conjugate
local notation "D₂" => shiftedHorizontal Q G η ηbar d.conjugate

open Coupling.Global TopologicalSpace Bochner.ProductCoordinates

namespace UnifiedCharts

local notation "mGraph" => bundleMetric H g₁ g₂ h
local notation "CC" => (F.unitaryChart mGraph hf)

variable [CompactSpace X]
    (reg : SourcePower.Regular H h)
    (power : ClosedPowerOn (SourcePower.fundamental H h) (sourceDim B V - 1))
local notation "cont" => SourcePower.Regular.continuous H h reg
local notation "μ" => sourceVolume H h cont

include power c d in
theorem anomaly_of_source_balance :
    ((∫ x, Frame.conjugate ((CC).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) -
      (∫ x, Frame.energy ((CC).operators I₂ T₁ T₂ D₁ D₂) x ∂μ) =
        -(CC).phi I₂ T₁ T₂ D₁ D₂ μ) ∧
    (F.IsHiggs I₁ I₂ T₁ T₂ → (CC).phi I₂ T₁ T₂ D₁ D₂ μ = 0) ∧
    (F.IsFlat D₁ D₂ → F.IsHiggs I₁ I₂ T₁ T₂ ∧ (CC).phi I₂ T₁ T₂ D₁ D₂ μ = 0) := by
  cases isEmpty_or_nonempty S with
  | inl e =>
    let _ : IsEmpty X := ⟨fun x => e.false (P.f x)⟩
    have hh : F.IsHiggs I₁ I₂ T₁ T₂ := ⟨fun x => isEmptyElim x,fun x => isEmptyElim x⟩
    simp only [GraphChart.phi,integral_of_isEmpty,sub_zero,neg_zero]
    exact ⟨trivial,fun _ => trivial,fun _ => ⟨hh,trivial⟩⟩
  | inr e =>
    let _ : Nonempty Y := nonempty_fiber P
    exact anomalyAll F hf h c d reg power

end UnifiedCharts

namespace ProperAxes

variable [ConnectedSpace Y] [FiniteDimensional ℂ R]
    {A : X → Opens (B × R)} {ι : X → Type j}
    {q : (x : X) → AdaptedCoordinates (P := P) H x (A x) (ι x)}
    (a : ProperAxes g₁ H θ θbar q)
    (hp : IsProperMap P.f)
    (pres : PreservesFiberForm g₁ H)
    (harm : ∀ x, (q x).Harmonic θ θbar)

/-- The harmonic equations imply the domain test for curvature.
The normalized comoment for the relative form suffices. -/
def unified_of_preserves : UnifiedCharts.{u,v,w,z,j} g₁ H θ θbar R := by
  let L := existsUnique_proper_comoment P g₁ H hp pres
  let M := L.exists.choose
  have hM := L.exists.choose_spec
  have hd : FiberDomain θ θbar M := by
    intro s b
    rw [hM.1.1]
    exact a.hamiltonian s b
  exact UnifiedCharts.of_operators
    (fun x => ⟨q x,a.horizontal x,a.vertical x,hd.admissible H a.conjugate _⟩)
    hM.2.2.1 (equivariant_iff_fiber.mpr hM.2.2.2) hM.2.1 pres harm

variable [CompactSpace X]

/-- In the compact source case the projection is automatically proper. -/
def source : UnifiedCharts.{u,v,w,z,j} g₁ H θ θbar R :=
  a.unified_of_preserves P.smooth.continuous.isProperMap pres harm

include hf a pres harm d in
theorem flat_to_higgs (hb : EitherBalance (P := P) H)
    (hF : F.IsFlat (shiftedHorizontal P H θ θbar a.conjugate) D₂) :
    F.IsHiggs I₁ I₂ T₁ T₂ :=
  UnifiedCharts.flat_to_higgs F hf (a.source pres harm) d hb hF

variable [ConnectedSpace U] [FiniteDimensional ℂ T]
    {A' : Z → Opens (B × T)} {ι' : Z → Type j'}
    {q' : (x : Z) → AdaptedCoordinates (P := Q) G x (A' x) (ι' x)}
    (b : ProperAxes g₂ G η ηbar q')
    (pres' : PreservesFiberForm g₂ G)
    (harm' : ∀ x, (q' x).Harmonic η ηbar)

include hf a pres harm b pres' harm' in
theorem flat_to_higgs_proper (hq : IsProperMap Q.f) (hb : EitherBalance (P := P) H)
    (hF : F.IsFlat (shiftedHorizontal P H θ θbar a.conjugate)
      (shiftedHorizontal Q G η ηbar b.conjugate)) :
    F.IsHiggs I₁ I₂ T₁ T₂ :=
  UnifiedCharts.flat_to_higgs F hf (a.source pres harm) (b.unified_of_preserves hq pres' harm') hb hF

end ProperAxes
end NonlinearBKNMorphism.Graphs.Hamiltonian
