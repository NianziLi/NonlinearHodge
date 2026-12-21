import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveHolomorphic
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveProjection
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveCompact

/-!
# Projective bundles as compact immersed families

From local holomorphic vector frames we construct both complex sources
needed for degree integration. The pure lift on the subbundle is the
horizontal lift for the projected connection, read in the complex atlas.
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
    {m : ℕ} (D : ProjectiveData B S E ι m)

local instance bundleSourceBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance bundleSourceRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance bundleSourceT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance bundleSourceSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable



open Graphs.ComplexCoordinates
local notation "X₀" => B × Subbundles.Projective537.Affine.Model m
set_option maxHeartbeats 750000


section
variable (L : D.frames.Connection) (f : D.HolomorphicFrames L)

def holomorphicCover : Cover (D.intrinsicJ L) X₀ := (D.complexCover L f).choose

theorem holomorphicCover_smooth : (D.holomorphicCover L f).Smooth :=
  (D.complexCover L f).choose_spec

abbrev HolomorphicSource := D.Source (D.holomorphicCover L f)

def sourceFamily :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    ImmersedFamily (inducedJ D.bundle (D.hLift L)) X₀ (D.HolomorphicSource L f) := by
  letI := ProjectiveModel.charts D.rank
  letI := ProjectiveModel.manifold D.rank
  exact D.familyOfCover (D.holomorphicCover L f) (D.holomorphicCover_smooth L f)
    (inducedJ D.bundle (D.hLift L)) rfl

theorem source_bijective :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    Function.Bijective (D.sourceFamily L f).u := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  exact (D.toOriginal (D.holomorphicCover L f)).bijective

/-- The horizontal lift is complex linear in the recovered atlas. -/
def sourceLift (x : D.HolomorphicSource L f) : B →ₗ[ℂ] X₀ := by
  letI := ProjectiveModel.charts D.rank
  letI := ProjectiveModel.manifold D.rank
  let C := D.holomorphicCover L f
  let y := D.toOriginal C x
  let e := C.realFrame y
  let R := D.hLift L
  let T : B →ₗ[ℝ] X₀ := e.symm.toLinearMap.comp (R.lift y)
  have ht (b : B) : T (Complex.I • b) = Complex.I • T b := by
    apply e.injective
    change e (e.symm (R.lift y (Complex.I • b))) = C.realFrame y (Complex.I • e.symm (R.lift y b))
    erw [e.apply_symm_apply,C.realFrame_I]
    change R.lift y (Complex.I • b) = D.intrinsicJ L y (e (e.symm (R.lift y b)))
    erw [e.apply_symm_apply]
    exact (splitJ_lift D.bundle R y b).symm
  exact
    { toFun := T
      map_add' := map_add T
      map_smul' := fun a b => by
        change T (a • b) = a • T b
        rw [← Complex.re_add_im a]
        simp only [add_smul,mul_smul,Complex.coe_smul,map_add,map_smul,ht] }

theorem sourceLift_eq (x : D.HolomorphicSource L f) (b : B) :
    let C := D.holomorphicCover L f
    let y := D.toOriginal C x
    C.realFrame y (D.sourceLift L f x b) = (D.hLift L).lift y b :=
  LinearEquiv.apply_symm_apply _ _

def sourcePure :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    (D.sourceFamily L f).PureLift := by
  letI := ProjectiveModel.charts D.rank
  letI := ProjectiveModel.manifold D.rank
  refine
    { lift := D.sourceLift L f
      right := ?_
      smooth := D.project_smooth (D.holomorphicCover L f) (D.holomorphicCover_smooth L f)
        (D.hLift L) }
  intro x b
  exact congrArg Prod.fst (D.sourceLift_eq L f x b)

end

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] {k : ℕ} {j : G →ₗᵢ[ℂ] E}
    {D} (h : D.Preserves j) (hk : Module.finrank ℂ G = k+1)
local instance bundleSourceT2' : T2Space (ℙ ℂ G) := Subbundles.Projective537.projective_t2
local instance bundleSourceSC' : SecondCountableTopology (ℙ ℂ G) := ProjectiveModel.secondCountable

namespace Preserves
local notation "H" => h.data hk
local notation "A₀" => B × Subbundles.Projective537.Affine.Model k
variable (L : D.frames.Connection)
    (hG : (h.data hk).HolomorphicFrames (h.connection L))

/-- The family of projective lines in the actual subbundle. -/
def subFamily :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    ImmersedFamily (inducedJ D.bundle (D.hLift L)) A₀
      ((H).HolomorphicSource (h.connection L) hG) := by
  letI := ProjectiveModel.charts D.rank
  letI := ProjectiveModel.manifold D.rank
  letI := ProjectiveModel.charts (H).rank
  letI := ProjectiveModel.manifold (H).rank
  exact h.through hk (inducedJ D.bundle (D.hLift L))
    ((H).sourceFamily (h.connection L) hG)

theorem subFamily_presents :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    h.Presents hk (h.subFamily hk L hG).u := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  exact ⟨(H).toOriginal ((H).holomorphicCover (h.connection L) hG),rfl⟩

def subPure :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    (h.subFamily hk L hG).PureLift := by
  letI := ProjectiveModel.charts D.rank
  letI := ProjectiveModel.manifold D.rank
  letI := ProjectiveModel.charts (H).rank
  letI := ProjectiveModel.manifold (H).rank
  let P := (H).sourcePure (h.connection L) hG
  exact { lift := P.lift, right := P.right, smooth := P.smooth }

end Preserves
end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
