import ComplexFiberBundle.Geometry.HodgeVariation.CommonLocalModel
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeMarking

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


/-- Fiberwise relative coordinates, centered in an ordinary open base
coordinate and compatible with the given complex total space. -/
def RegularTrial (W K : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    {T : Type*} [TopologicalSpace T] {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace W T] [ChartedSpace K Y] (p : Y → T) [∀ z, ChartedSpace ℂ (Fiber p z)] (t : T) : Prop :=
  ∃ (A : Type) (_n : NormedAddCommGroup A) (_s : NormedSpace ℂ A)
    (_d : FiniteDimensional ℂ A) (U : OpenPartialHomeomorph T A),
    t ∈ U.source ∧ U t = 0 ∧
    (∀ᶠ a in 𝓝 t, ContMDiffAt 𝓘(ℂ,W) 𝓘(ℂ,A) 1 U a) ∧
    ∃ (Λ : Type) (V : Λ → Set (Fiber p t)) (Z : RelativeCover V A Y),
      (∀ i, IsOpen (V i)) ∧ (∀ x, ∃ i, x ∈ V i) ∧
      Z.m = Subtype.val ∧ Z.p = U ∘ p ∧
      ∀ i x, x ∈ V i →
        (∀ᶠ y in 𝓝 x.val, ContMDiffAt 𝓘(ℂ,K) 𝓘(ℂ,A × ℂ) 1 (Z.E i) y) ∧
        ∀ᶠ w in 𝓝 (Z.E i x.val), ContMDiffAt 𝓘(ℂ,A × ℂ) 𝓘(ℂ,K) 1 (Z.E i).symm w

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
