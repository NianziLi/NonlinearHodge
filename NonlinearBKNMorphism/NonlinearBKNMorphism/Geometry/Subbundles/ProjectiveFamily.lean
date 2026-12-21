import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveConnection
import NonlinearBKNMorphism.Geometry.Subbundles.OperatorChange
import NonlinearBKNMorphism.Geometry.Subbundles.AffineInduces
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveAdapted

/-!
# Immersed presentations of projective subbundles

Only the source of the inclusion needs a separate holomorphic
presentation. Its image, all the fibre identifications and the
adaptedness of the projective charts follow from the original
transition-invariant vector subspace.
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

local instance actualBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance actualRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance actualT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance actualSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable


variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] {k : ℕ} {j : G →ₗᵢ[ℂ] E}
    {T : Type*} [TopologicalSpace T] [ChartedSpace (B × Model k) T]
    (h : D.Preserves j) (hk : Module.finrank ℂ G = k+1)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ B] [T2Space S] [SecondCountableTopology S]
    [IsManifold 𝓘(ℂ,B) 1 S] in
theorem unitary_gaugeAt (L : D.frames.Connection) (hl : L.Metric) (s : S) :
    unitaryAt (L.gaugeAt s) 0 := by
  have he : L.gaugeAt s 0 = L.form (D.frames.indexAt s) s := by
    rw [Connection.gaugeAt,Connection.centered,add_zero,inBase_center]
  intro v x y
  rw [he]
  exact hl _ _ (D.frames.mem_baseSet_at s) v x y

namespace Preserves

/-- The chosen source parametrizes the actual total space of lines. -/
def Presents (f : T → D.Space) : Prop :=
  ∃ e : T ≃ (h.data hk).Space, f = h.inclusion hk ∘ e

omit [TopologicalSpace T] [ChartedSpace (B × Model k) T] [FiniteDimensional ℂ B]
    [T2Space S] [SecondCountableTopology S] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem Presents.injective {f : T → D.Space} (hf : h.Presents hk f) :
    Function.Injective f := by
  obtain ⟨e,rfl⟩ := hf
  exact (h.injective hk).comp e.injective

omit [TopologicalSpace T] [ChartedSpace (B × Model k) T] [FiniteDimensional ℂ B]
    [T2Space S] [SecondCountableTopology S] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem Presents.range {f : T → D.Space} (hf : h.Presents hk f) :
    Set.range f = Set.range (h.inclusion hk) := by
  obtain ⟨e,rfl⟩ := hf
  rw [Set.range_comp,Set.range_eq_univ.mpr e.surjective,Set.image_univ]

theorem image :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    ∀ {R : RealConnection B (Model m) D.proj}
      (F : ImmersedFamily (inducedJ D.bundle R) (B × Model k) T),
      h.Presents hk F.u → ImageOfLines F D.affine.point (fun _ => j) := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  intro R F hf
  apply D.coordinates.image (D.adapted j h) hk (hf.injective h hk)
  intro s
  rw [← h.fiber_image hk s,← hf.range h hk]
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    have hp : (D.proj ∘ F.u) (F.fiberInclusion s x) = s :=
      (show {t // (D.proj ∘ F.u) t = s} from x).property
    exact ⟨_,⟨⟨_,rfl⟩,hp⟩,rfl⟩
  · rintro ⟨_,⟨⟨x,rfl⟩,hp⟩,rfl⟩
    exact ⟨(show {t // (D.proj ∘ F.u) t = s} from ⟨x,hp⟩),rfl⟩

end Preserves
end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
