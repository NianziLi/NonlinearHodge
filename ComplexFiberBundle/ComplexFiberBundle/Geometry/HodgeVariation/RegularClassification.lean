import ComplexFiberBundle.Geometry.HodgeVariation.RegularTrial
import ComplexFiberBundle.Geometry.HodgeVariation.DirectMarkedClassification

noncomputable section
open Filter Topology Set TopologicalSpace
open scoped Manifold ContDiff Classical
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates SurfaceMarking
open SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas SurfaceMarking.MarkedClassification
open SurfaceMarking.MarkedSeparation
open DiskMotion DiskMotion.LocalDirections

universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ σ : Type} {D : CurveDisks X ι}
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  {W K : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  {T : Type*} [TopologicalSpace T] [ChartedSpace W T]
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace K Y]
  {p : Y → T} [∀ z, ChartedSpace ℂ (Fiber p z)] {t : T}
  {S : Type v} [TopologicalSpace S] [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S}
  {Λ : Type*} {V : Λ → Set X}
  {M : Cover D B κ}

set_option maxHeartbeats 2400000

namespace ProductComparison

open SurfaceMarking.MarkedPoints

/-- The marked complex manifolds and universal projection are chosen
before any particular test family is given. -/
def ClassifiesRegularTrials (o : SurfaceOrientation S) (g : ℕ) : Prop :=
  let V := Fin (3*g-3) → ℂ
  let L := V × ℂ
  ∃ (_tb : TopologicalSpace ↥(smoothClasses.{u,v} o))
    (_cb : ChartedSpace V ↥(smoothClasses.{u,v} o))
    (_tt : TopologicalSpace (TotalSpace.{u,v} o))
    (_ct : ChartedSpace L (TotalSpace.{u,v} o)),
    T2Space ↥(smoothClasses.{u,v} o) ∧ IsManifold 𝓘(ℂ,V) 1 ↥(smoothClasses.{u,v} o) ∧
    T2Space (TotalSpace.{u,v} o) ∧ IsManifold 𝓘(ℂ,L) 1 (TotalSpace.{u,v} o) ∧
    ContMDiff 𝓘(ℂ,L) 𝓘(ℂ,V) 1 (base.{u,v} o) ∧
    ∀ (W K : Type) (B : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W]
      [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ W] [FiniteDimensional ℂ K]
      [TopologicalSpace B] [ChartedSpace W B] [IsManifold 𝓘(ℝ,W) ∞ B]
      (Y : Type u) [TopologicalSpace Y] [T2Space Y] [ChartedSpace K Y]
      (p : Y → B) [∀ z, ChartedSpace ℂ (Fiber p z)]
      (hx : ∀ z, ComplexAtlas (Fiber p z)) (m : ∀ z, S ≃ₜ Fiber p z),
      ContMDiff 𝓘(ℂ,K) 𝓘(ℂ,W) 1 p → RegularMark W K o m → (∀ z, RegularTrial W K p z) →
        ∃! φ : B → ↥(smoothClasses.{u,v} o), ContMDiff 𝓘(ℂ,W) 𝓘(ℂ,V) 1 φ ∧
          ∃! e, MarkedIso W K L hx m φ e

end ProductComparison
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
