import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveBundle

/-!
# Projectivization of a linear subbundle

An isometric inclusion with transition-invariant image determines its
own vector atlas by restriction. The maps of projective fibres assemble
to an injective map of total spaces. In all corresponding local frames
this map is the same fixed projective inclusion.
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
    [TopologicalSpace S] [ChartedSpace B S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} (D : ProjectiveData B S E ι m)


open Subbundles.Projective537

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] {k : ℕ} {j : G →ₗᵢ[ℂ] E} {D}
    (h : D.Preserves j)

namespace Preserves

include h

theorem restrict_eq {i b : ι} {s : S} (hs : s ∈ D.frames.baseSet i ∩ D.frames.baseSet b)
    (v : G) :
    j (compress j (D.frames.coordChange i b s) v) = D.frames.coordChange i b s (j v) := by
  obtain ⟨w,hw⟩ := h i b s hs v
  refine Eq.trans ?_ hw
  apply congrArg j
  apply ext_inner_left ℂ
  intro z
  let J := j.toContinuousLinearMap
  change ⟪z,J.adjoint (D.frames.coordChange i b s (j v))⟫_ℂ = ⟪z,w⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right,← hw]
  exact j.inner_map_map z w

def atlas : Atlas B S G ι where
  baseSet := D.frames.baseSet
  isOpen_baseSet := D.frames.isOpen_baseSet
  indexAt := D.frames.indexAt
  mem_baseSet_at := D.frames.mem_baseSet_at
  coordChange i b s := compress j (D.frames.coordChange i b s)
  coordChange_self i s hs v := j.injective ((h.restrict_eq ⟨hs,hs⟩ v).trans
    (D.frames.coordChange_self i s hs _))
  continuousOn_coordChange i b :=
    (compress j).continuous.comp_continuousOn (D.frames.continuousOn_coordChange i b)
  coordChange_comp i b c s hs v := by
    apply j.injective
    rw [h.restrict_eq ⟨hs.1.2,hs.2⟩,h.restrict_eq hs.1,h.restrict_eq ⟨hs.1.1,hs.2⟩]
    exact D.frames.coordChange_comp i b c s hs (j v)
  smooth i b := ((compress j).contDiff.contMDiff.comp_contMDiffOn (D.frames.smooth i b))

theorem unitary : h.atlas.UnitaryFrames := by
  intro i b s hs v
  change ‖compress j (D.frames.coordChange i b s) v‖ = ‖v‖
  rw [← j.norm_map (compress _ _ _),h.restrict_eq hs,D.unitary i b s hs,j.norm_map]

variable (hk : Module.finrank ℂ G = k+1)

def data : ProjectiveData B S G ι k := ⟨h.atlas,h.unitary,hk⟩
local notation "F" => h.data hk

def inclusion (x : (F).Space) : D.Space :=
  D.pack ((F).proj x) (projectiveMap j ((F).ray x))

theorem injective : Function.Injective (h.inclusion hk) := by
  intro x y hxy
  have he : (F).proj x = (F).proj y := congrArg D.proj hxy
  have hp : (F).ray x = (F).ray y :=
    Projectivization.map_injective j.toLinearMap j.injective (congrArg D.ray hxy)
  exact ((F).pack_proj x).symm.trans
    ((congrArg₂ (F).pack he hp).trans ((F).pack_proj y))

theorem reads (i : ι) (x : (F).Space) (hx : (F).proj x ∈ D.frames.baseSet i) :
    (D.product i (h.inclusion hk x)).2 = projectiveMap j ((F).product i x).2 := by
  let s := (F).proj x
  let b := D.frames.indexAt s
  have hb : s ∈ D.frames.baseSet b := D.frames.mem_baseSet_at s
  change D.unitary.lineChange b i s (projectiveMap j ((F).ray x)) =
    projectiveMap j ((F).unitary.lineChange b i s ((F).ray x))
  generalize (F).ray x = p
  induction p using Projectivization.ind with
  | h v hv =>
    obtain ⟨_,he⟩ := D.unitary.lineChange_mk hb hx (j v)
      ((map_ne_zero_iff j j.injective).mpr hv)
    obtain ⟨_,hg⟩ := (F).unitary.lineChange_mk (i := b) (j := i) (s := s) hb hx v hv
    unfold projectiveMap
    rw [projective_inclusion,he,hg,projective_inclusion]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      ⟨1,by rw [one_smul];exact h.restrict_eq ⟨hb,hx⟩ v⟩

theorem fiber_image (s : S) :
    (fun x => (D.product (D.frames.indexAt s) x).2) '' (Set.range (h.inclusion hk) ∩ D.proj ⁻¹' {s}) =
      Set.range (projectiveMap j) := by
  ext q
  constructor
  · rintro ⟨_,⟨⟨x,rfl⟩,hx⟩,rfl⟩
    have hs : (F).proj x = s := hx
    exact ⟨_,(h.reads hk (D.frames.indexAt s) x (by rw [hs]; exact D.frames.mem_baseSet_at s)).symm⟩
  · rintro ⟨p,rfl⟩
    let x := (F).pack s p
    refine ⟨h.inclusion hk x,⟨⟨x,rfl⟩,rfl⟩,?_⟩
    exact congrArg Prod.snd (D.prod_center (h.inclusion hk x))

end Preserves

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
