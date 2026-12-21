import NonlinearBKNMorphism.Geometry.Subbundles.VectorDegrees
import NonlinearBKNMorphism.Geometry.Subbundles.OperatorHarmonic

/-!
# Flatness detected by the exact adiabatic degree

For a Higgs subbundle of a harmonic bundle the full connection preserves
the subbundle exactly when the degree of its projective family vanishes
at the chosen positive scale.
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

local instance vanishingBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance vanishingRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance vanishingT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance vanishingSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable


variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] {k : ℕ} {j : G →ₗᵢ[ℂ] E}
    {T : Type*} [TopologicalSpace T] [ChartedSpace (B × Model k) T]
    (h : D.Preserves j) (hk : Module.finrank ℂ G = k+1)

namespace Preserves

variable [IsManifold 𝓘(ℂ,B × Model k) 1 T]
    [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T] [T2Space T] [CompactSpace T]
    [MeasurableSpace (ℙ ℂ G)] [BorelSpace (ℙ ℂ G)]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (L : D.frames.Connection)  (hΩ : SmoothTwo (D.dualForm L))
    {η : Subfibrations.TwoForm B S}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hn : 0 < Module.finrank ℂ B)

local notation "n₀" => Module.finrank ℂ B

include hn in
set_option maxHeartbeats 900000 in
theorem zero_iff_flat (M : D.frames.Higgs) (q : Equations L M) (hM : HiggsOn j L M) {l : ℝ} (hl' : 0 < l) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    ∀ {g : FiberwiseKahlerMetric D.bundle} {R : RealConnection B (Model m) D.proj}
      (hg : D.affine.FubiniStudy g) (hr : D.affine.Parallel L.gaugeAt R)
      (F : ImmersedFamily (inducedJ D.bundle R) (B × Model k) T)
      {θ : AlmostHiggsField D.bundle} {θbar : (x : D.Space) → antiSpace B →ₗ[ℂ] D.bundle.T10 x}
      (hs : SmoothConjugateField D.bundle θbar) (H : F.PureLift),
      h.Presents hk F.u →
      D.affine.acts (fun s v => M.form (D.frames.indexAt s) s v) θ θbar →
      let ind := D.affine.induces L.diff (unitary_gaugeAt L q.metric) hg hr
      F.exteriorDegree (realHiggs D.bundle θ) (shiftedHorizontal D.bundle R θ θbar hs)
        (verticalModel g) (D.dualForm L) 0 (H.splitForm (D.dualForm L) η l)
        (H.hermitian_of_induces ind hΩ hη hl') = 0 ↔ FlatOn j L M := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  intro g R hg hr F θ θbar hs H hf hm
  let : CompactSpace S := isCompact_univ_iff.mp
    ((Set.range_eq_univ.mpr F.surj) ▸ isCompact_range (D.smooth_proj.comp F.smooth).continuous)
  have hc : 0 < (n₀+k-1).choose k := Nat.choose_pos (by omega)
  have hd : 0 < Module.finrank ℂ G := by rw [hk]; simp
  have hnz : -(l ^ (n₀-1)) / Module.finrank ℂ G * ((n₀+k-1).choose k : ℝ) ≠ 0 :=
    mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hl'.ne')) (by positivity))
      (by positivity)
  have he := h.adiabatic hk L q.metric hΩ hη hn M hl' hg hr F hs H hf hm
  refine Iff.trans ?_ (h.flat_of_higgs_iff q hη hn hM).symm
  constructor
  · intro h₀
    exact (mul_eq_zero.mp (he.symm.trans h₀)).resolve_left hnz
  · intro h₀
    exact he.trans (mul_eq_zero.mpr (Or.inr h₀))

end Preserves
end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
