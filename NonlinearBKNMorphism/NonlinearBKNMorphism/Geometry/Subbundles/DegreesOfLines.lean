import NonlinearBKNMorphism.Geometry.Subbundles.ProjectivePresentation
import NonlinearBKNMorphism.Geometry.Subbundles.AdaptedHolomorphic
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectedSlope
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectedDegree

/-!
# Degrees on the bundles of lines of an inclusion

The two complex sources, their maps to the total space, the horizontal
lift on the smaller projective bundle and the canonical transgression on
the larger one all come from the vector data.
-/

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

local instance lineDegreeBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance lineDegreeRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance lineDegreeT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance lineDegreeSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable


variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] {k : ℕ} {j : G →ₗᵢ[ℂ] E}
    (h : D.Preserves j) (hk : Module.finrank ℂ G = k+1)

namespace Preserves

variable [CompactSpace S]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (L : D.frames.Connection) (f : D.AdaptedFrames j L)
    {η : Subfibrations.TwoForm B S}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hn : 0 < Module.finrank ℂ B)

local notation "n₀" => Module.finrank ℂ B

set_option maxHeartbeats 1450000

local instance linesBorel (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] :
    MeasurableSpace (ℙ ℂ U) := borel _
local instance linesBorelSpace (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] :
    BorelSpace (ℙ ℂ U) := ⟨rfl⟩

include hn

theorem projective_slope (hl : L.Metric) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    let F := h.subFamily hk L (f.subbundle h hk)
    let Q := D.sourceFamily L f.ambient
    let ind := D.affine.induces L.diff (unitary_gaugeAt L hl)
      (D.fubiniStudy_eq L) (D.hLift_parallel L)
    F.canonicalDegree ind (D.dual_smooth L) hη
      (intrinsicTransgression (D.dual_smooth L) (Q.slice_of_induces ind (D.dual_smooth L)) 0) =
      wedgeDegree η hη L.chernForm / Module.finrank ℂ E -
      wedgeDegree η hη (h.connection L).chernForm / Module.finrank ℂ G := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  exact h.projected_slope hk L hl hη hn _ _ (h.subFamily_presents hk L (f.subbundle h hk))
    (D.source_bijective L f.ambient)

theorem projective_degree (hl : L.Metric) (M : D.frames.Higgs) {l : ℝ} (hl' : 0 < l) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    let F := h.subFamily hk L (f.subbundle h hk)
    let H := h.subPure hk L (f.subbundle h hk)
    let ind := D.affine.induces L.diff (unitary_gaugeAt L hl)
      (D.fubiniStudy_eq L) (D.hLift_parallel L)
    F.exteriorDegree (realHiggs D.bundle (D.tauHiggs M))
      (shiftedHorizontal D.bundle (D.hLift L) (D.tauHiggs M) (D.tauConjugate M)
        (D.tauConjugate_smooth M))
      (verticalModel (D.fubiniStudy L)) (D.dualForm L) 0 (H.splitForm (D.dualForm L) η l)
      (H.hermitian_of_induces ind (D.dual_smooth L) hη hl') =
      -(l ^ (n₀-1)) / Module.finrank ℂ G * ((n₀+k-1).choose k : ℝ) *
        wedgeDegree η hη (h.connection L).chernForm := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  exact h.projected_degree hk L hη hn hl M hl' _
    (h.subPure hk L (f.subbundle h hk)) (h.subFamily_presents hk L (f.subbundle h hk))

theorem projective_zero_iff_flat (M : D.frames.Higgs) (q : Equations L M)
    (hM : HiggsOn j L M) {l : ℝ} (hl' : 0 < l) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    let F := h.subFamily hk L (f.subbundle h hk)
    let H := h.subPure hk L (f.subbundle h hk)
    let ind := D.affine.induces L.diff (unitary_gaugeAt L q.metric)
      (D.fubiniStudy_eq L) (D.hLift_parallel L)
    F.exteriorDegree (realHiggs D.bundle (D.tauHiggs M))
      (shiftedHorizontal D.bundle (D.hLift L) (D.tauHiggs M) (D.tauConjugate M)
        (D.tauConjugate_smooth M))
      (verticalModel (D.fubiniStudy L)) (D.dualForm L) 0 (H.splitForm (D.dualForm L) η l)
      (H.hermitian_of_induces ind (D.dual_smooth L) hη hl') = 0 ↔ FlatOn j L M := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  exact h.projected_zero_iff_flat hk L hη hn M q hM hl' _
    (h.subPure hk L (f.subbundle h hk)) (h.subFamily_presents hk L (f.subbundle h hk))

end Preserves
end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
