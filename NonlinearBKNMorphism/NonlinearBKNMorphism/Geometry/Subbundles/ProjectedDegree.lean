import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveFlatness
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveTau
import NonlinearBKNMorphism.Geometry.Subbundles.FubiniStudy
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveParallel

/-! Corollary 5.38 with the projectivized connection and the negative
infinitesimal action. In the flatness test both operators on the vector
bundle keep the original sign. -/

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

local instance tauDegvanishingBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance tauDegvanishingRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance tauDegvanishingT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance tauDegvanishingSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable


variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] {k : ℕ} {j : G →ₗᵢ[ℂ] E}
    {T : Type*} [TopologicalSpace T] [ChartedSpace (B × Model k) T]
    (h : D.Preserves j) (hk : Module.finrank ℂ G = k+1)

namespace Preserves

variable [IsManifold 𝓘(ℂ,B × Model k) 1 T]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T] [T2Space T] [CompactSpace T]
    [MeasurableSpace (ℙ ℂ G)] [BorelSpace (ℙ ℂ G)]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (L : D.frames.Connection)
    {η : Subfibrations.TwoForm B S}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hn : 0 < Module.finrank ℂ B)

local notation "n₀" => Module.finrank ℂ B

set_option maxHeartbeats 1450000

include hn in
theorem projected_degree (hl : L.Metric) (M : D.frames.Higgs) {l : ℝ} (hl' : 0 < l) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    ∀ (F : ImmersedFamily (inducedJ D.bundle (D.hLift L)) (B × Model k) T) (H : F.PureLift),
      h.Presents hk F.u →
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
  intro F H hf
  exact h.adiabatic hk L hl (D.dual_smooth L) hη hn (D.oppositeHiggs M) hl'
    (D.fubiniStudy_eq L) (D.hLift_parallel L) F (D.tauConjugate_smooth M) H hf
    (D.affine_tau_acts M)

include hn in
theorem projected_zero_iff_flat (M : D.frames.Higgs) (q : Equations L M)
    (hM : HiggsOn j L M) {l : ℝ} (hl' : 0 < l) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    ∀ (F : ImmersedFamily (inducedJ D.bundle (D.hLift L)) (B × Model k) T) (H : F.PureLift),
      h.Presents hk F.u →
      let ind := D.affine.induces L.diff (unitary_gaugeAt L q.metric)
        (D.fubiniStudy_eq L) (D.hLift_parallel L)
      F.exteriorDegree (realHiggs D.bundle (D.tauHiggs M))
        (shiftedHorizontal D.bundle (D.hLift L) (D.tauHiggs M) (D.tauConjugate M)
          (D.tauConjugate_smooth M))
        (verticalModel (D.fubiniStudy L)) (D.dualForm L) 0 (H.splitForm (D.dualForm L) η l)
        (H.hermitian_of_induces ind (D.dual_smooth L) hη hl') = 0 ↔ FlatOn j L M := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  intro F H hf
  let : CompactSpace S := isCompact_univ_iff.mp
    ((Set.range_eq_univ.mpr F.surj) ▸ isCompact_range (D.smooth_proj.comp F.smooth).continuous)
  have hc : 0 < (n₀+k-1).choose k := Nat.choose_pos (by omega)
  have hd : 0 < Module.finrank ℂ G := by rw [hk]; simp
  have hnz : -(l ^ (n₀-1)) / Module.finrank ℂ G * ((n₀+k-1).choose k : ℝ) ≠ 0 :=
    mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hl'.ne')) (by positivity))
      (by positivity)
  have he := h.projected_degree hk L hη hn q.metric M hl' F H hf
  refine Iff.trans ?_ (h.flat_of_higgs_iff q hη hn hM).symm
  constructor
  · intro h₀
    exact (mul_eq_zero.mp (he.symm.trans h₀)).resolve_left hnz
  · intro h₀
    exact he.trans (mul_eq_zero.mpr (Or.inr h₀))

end Preserves
end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
