import NonlinearBKNMorphism.Geometry.Subbundles.FubiniStudy
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveParallel
import NonlinearBKNMorphism.Geometry.Subbundles.VectorDegrees

/-! Proposition 5.37 with the metric and horizontal lift of the given connection. -/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

open Subbundles Subbundles.Projective537 Subbundles.Projective537.Affine
open Subfibrations
open Graphs Graphs.SmoothMorphism Transgression
open Subfibrations.ImmersedFamily.Projective
open Subfibrations.ImmersedFamily (intrinsicTransgression)
open Graphs.Hamiltonian.GeometricData
open Bochner MetricTensor MeasureTheory Coupling Coupling.Global Graphs.Hamiltonian
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing

variable {B E : Type} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} {D : ProjectiveData B S E ι m}

local instance chSlopeBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance chSlopeRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance chSlopeT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance chSlopeSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable


variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] {k : ℕ} {j : G →ₗᵢ[ℂ] E}
    {T : Type*} [TopologicalSpace T] [ChartedSpace (B × Model k) T]
    (h : D.Preserves j) (hk : Module.finrank ℂ G = k+1)

namespace Preserves

variable [IsManifold 𝓘(ℂ,B × Model k) 1 T]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T] [T2Space T] [CompactSpace T]
    [MeasurableSpace (ℙ ℂ G)] [BorelSpace (ℙ ℂ G)]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (L : D.frames.Connection) (hl : L.Metric)
    {η : Subfibrations.TwoForm B S}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hn : 0 < Module.finrank ℂ B)

local notation "n₀" => Module.finrank ℂ B

include hl hn

section Mean

variable [MeasurableSpace (ℙ ℂ E)] [BorelSpace (ℙ ℂ E)] [CompactSpace S]
    {X' : Type*} [TopologicalSpace X'] [ChartedSpace (B × Model m) X']
    [IsManifold 𝓘(ℂ,B × Model m) 1 X']
    [MeasurableSpace X'] [BorelSpace X'] [SecondCountableTopology X']
    [CompactSpace X'] [T2Space X']

set_option maxHeartbeats 1350000 in
theorem projected_slope :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    ∀ (F : ImmersedFamily (inducedJ D.bundle (D.hLift L)) (B × Model k) T)
      (Q : ImmersedFamily (inducedJ D.bundle (D.hLift L)) (B × Model m) X'),
      h.Presents hk F.u → Function.Bijective Q.u →
      let ind := D.affine.induces L.diff (unitary_gaugeAt L hl)
        (D.fubiniStudy_eq L) (D.hLift_parallel L)
      F.canonicalDegree ind (D.dual_smooth L) hη
        (intrinsicTransgression (D.dual_smooth L) (Q.slice_of_induces ind (D.dual_smooth L)) 0) =
        wedgeDegree η hη L.chernForm / Module.finrank ℂ E -
        wedgeDegree η hη (h.connection L).chernForm / Module.finrank ℂ G := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  exact h.slope hk L hl (D.dual_smooth L) hη hn (D.fubiniStudy_eq L) (D.hLift_parallel L)

end Mean
end Preserves
end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
