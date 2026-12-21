import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveFamily
import NonlinearBKNMorphism.Geometry.Subbundles.VectorLineDegree

/-!
# Projective degrees for the actual ambient and projected connections

The correction in Proposition 5.37 comes from the entire projective
bundle. The term for the subbundle is the exterior integral of the
first Chern form of the projected vector bundle connection. The same
term occurs in Corollary 5.38.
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

local instance degreeBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance degreeRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance degreeT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance degreeSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable


variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] {k : ℕ} {j : G →ₗᵢ[ℂ] E}
    {T : Type*} [TopologicalSpace T] [ChartedSpace (B × Model k) T]
    (h : D.Preserves j) (hk : Module.finrank ℂ G = k+1)

namespace Preserves

variable [IsManifold 𝓘(ℂ,B × Model k) 1 T]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T] [T2Space T] [CompactSpace T]
    [MeasurableSpace (ℙ ℂ G)] [BorelSpace (ℙ ℂ G)]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (L : D.frames.Connection) (hl : L.Metric) (hΩ : SmoothTwo (D.dualForm L))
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

set_option maxHeartbeats 900000 in
/-- Proposition 5.37 for the canonical inclusion, in any immersed
presentation of the two projective bundles. -/
theorem slope :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    ∀ {g : FiberwiseKahlerMetric D.bundle} {R : RealConnection B (Model m) D.proj}
      (hg : D.affine.FubiniStudy g) (hr : D.affine.Parallel L.gaugeAt R)
      (F : ImmersedFamily (inducedJ D.bundle R) (B × Model k) T)
      (Q : ImmersedFamily (inducedJ D.bundle R) (B × Model m) X'),
      h.Presents hk F.u → Function.Bijective Q.u →
      let ind := D.affine.induces L.diff (unitary_gaugeAt L hl) hg hr
      F.canonicalDegree ind hΩ hη (intrinsicTransgression hΩ (Q.slice_of_induces ind hΩ) 0) =
        wedgeDegree η hη L.chernForm / Module.finrank ℂ E -
        wedgeDegree η hη (h.connection L).chernForm / Module.finrank ℂ G := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  intro g R hg hr F Q hf hQ
  have ind := D.affine.induces L.diff (unitary_gaugeAt L hl) hg hr
  have he := D.affine.projective_degree L.diff (unitary_gaugeAt L hl)
    (h.image hk F hf) ind hΩ hη (Q := Q) (D.coordinates.all_lines hQ) hn
  rw [wedgeDegree_eq_degree hη hn,wedgeDegree_eq_degree hη hn,← wedgeVolume_eq_metric,
    hk,Nat.cast_add,Nat.cast_one]
  exact he

end Mean

set_option maxHeartbeats 900000 in
/-- Corollary 5.38, with the actual endomorphism field in the preferred
vector bundle frames. -/
theorem adiabatic (M : D.frames.Higgs) {l : ℝ} (hl' : 0 < l) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    ∀ {g : FiberwiseKahlerMetric D.bundle} {R : RealConnection B (Model m) D.proj}
      (hg : D.affine.FubiniStudy g) (hr : D.affine.Parallel L.gaugeAt R)
      (F : ImmersedFamily (inducedJ D.bundle R) (B × Model k) T)
      {θ : AlmostHiggsField D.bundle} {θbar : (x : D.Space) → antiSpace B →ₗ[ℂ] D.bundle.T10 x}
      (hs : SmoothConjugateField D.bundle θbar) (H : F.PureLift),
      h.Presents hk F.u →
      D.affine.acts (fun s v => M.form (D.frames.indexAt s) s v) θ θbar →
      let ind := D.affine.induces L.diff (unitary_gaugeAt L hl) hg hr
      F.exteriorDegree (realHiggs D.bundle θ) (shiftedHorizontal D.bundle R θ θbar hs)
        (verticalModel g) (D.dualForm L) 0 (H.splitForm (D.dualForm L) η l)
        (H.hermitian_of_induces ind hΩ hη hl') =
        -(l ^ (n₀-1)) / Module.finrank ℂ G * ((n₀+k-1).choose k : ℝ) *
          wedgeDegree η hη (h.connection L).chernForm := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  intro g R hg hr F θ θbar hs H hf hm
  have ind := D.affine.induces L.diff (unitary_gaugeAt L hl) hg hr
  have he := D.affine.split_adiabatic L.diff (unitary_gaugeAt L hl)
    (h.image hk F hf) ind hΩ hη hs H hm hn hl'
  rw [wedgeDegree_eq_degree hη hn,← wedgeVolume_eq_metric,hk,Nat.cast_add,Nat.cast_one]
  exact he

end Preserves
end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
