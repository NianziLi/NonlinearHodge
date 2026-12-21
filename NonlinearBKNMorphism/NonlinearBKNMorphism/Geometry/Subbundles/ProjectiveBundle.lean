import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveVertical
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveCharts

/-!
# The projective bundle of a unitary vector atlas

The projection, relative complex structure, local product charts and
projective points all come from the original linear transition functions.
Block preservation in the vector bundle gives adaptedness on the space
of lines.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

open Subbundles.Projective537.Affine
open Subfibrations.ImmersedFamily.Projective
open Subfibrations

variable {B : Type} {S E ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} (D : ProjectiveData B S E ι m)

local instance realBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance baseRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance fiberT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance fiberSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable


def bundle :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    ComplexFiberBundleOver B (Model m) D.Space S (ℙ ℂ E) := by
  letI := ProjectiveModel.charts D.rank
  letI := ProjectiveModel.manifold D.rank
  have ht : Nontrivial E := (Module.finrank_pos_iff (R := ℂ)).mp (by rw [D.rank];simp)
  have hf := D.probes.frame D.smooth_proj
  exact
    { f := D.proj
      surjective := fun s => ⟨D.pack s (Classical.arbitrary _),rfl⟩
      smooth := D.smooth_proj
      locallyTrivial := fun s =>
        ⟨_,_,D.frames.mem_baseSet_at s,D.trivialization (D.frames.indexAt s)⟩
      J := D.verticalJ
      square := D.square
      smooth_J := Vertical.smooth hf
      integrable := Vertical.integrable D.square hf }

def affine :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    AffineLines D.bundle m E := by
  letI := ProjectiveModel.charts D.rank
  letI := ProjectiveModel.manifold D.rank
  exact
    { rank := D.rank
      point := fun s x => (D.product (D.frames.indexAt s) x).2
      continuous := fun s x hx =>
        ((D.product (D.frames.indexAt s)).continuousAt
          (show x ∈ (D.product (D.frames.indexAt s)).source from
            (show D.proj x ∈ D.frames.baseSet (D.frames.indexAt s) by
              rw [show D.proj x = s from hx];exact D.frames.mem_baseSet_at s))).snd
      smooth := fun s x hx e he => D.smooth_coord (D.frames.indexAt s) e (x := x)
        (by rw [show D.proj x = s from hx];exact D.frames.mem_baseSet_at s) he
      vertical := fun s x hx e he => D.coord_vertical (x := x) (i := D.frames.indexAt s)
        (by rw [show D.proj x = s from hx];exact D.frames.mem_baseSet_at s) e he }

def coordinates :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    ProjectiveCharts D.affine := by
  letI := ProjectiveModel.charts D.rank
  letI := ProjectiveModel.manifold D.rank
  refine
    { U := fun s => D.frames.baseSet (D.frames.indexAt s)
      neighborhood := fun s =>
        (D.frames.isOpen_baseSet _).mem_nhds (D.frames.mem_baseSet_at s)
      fromLine := fun s y p => (D.product (D.frames.indexAt s)).symm (y,p)
      basepoint := fun _ _ _ _ => rfl
      reads := fun s y hy p => congrArg Prod.snd
        ((D.product (D.frames.indexAt s)).right_inv (x := (y,p)) ⟨hy,mem_univ _⟩)
      recovers := fun s x hx => (D.product (D.frames.indexAt s)).left_inv (x := x) hx
      smooth := fun s => D.smooth_const _ s (D.frames.mem_baseSet_at s)
      change := fun s y => D.unitary.rotation (D.frames.indexAt y) (D.frames.indexAt s) y
      overlap := ?_ }
  intro s y _ x hx
  subst y
  change (D.product (D.frames.indexAt s) x).2 = D.unitary.lineChange _ _ _
    (D.product (D.frames.indexAt (D.proj x)) x).2
  rw [D.prod_center]
  rfl

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (j : G →ₗᵢ[ℂ] E)

/-- Stability of the distinguished linear subspace on frame overlaps. -/
def Preserves : Prop :=
  ∀ i k s, s ∈ D.frames.baseSet i ∩ D.frames.baseSet k → ∀ v,
    D.frames.coordChange i k s (j v) ∈ Set.range j

theorem adapted (h : D.Preserves j) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    D.coordinates.AdaptedTo (fun _ => j) := by
  intro s y hy v
  let i := D.frames.indexAt y
  let k := D.frames.indexAt s
  change D.unitary.rotation i k y (j v) ∈ Set.range j
  rw [D.unitary.rotation_apply (D.frames.mem_baseSet_at y) (show y ∈ D.frames.baseSet k from hy)]
  exact h i k y ⟨D.frames.mem_baseSet_at y,hy⟩ v

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
