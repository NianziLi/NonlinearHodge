import NonlinearBKNMorphism.Geometry.ParallelTransport.FirstIntegralPlaques
import NonlinearBKNMorphism.Geometry.ParallelTransport.ProperFlatProducts
import NonlinearBKNMorphism.Geometry.FlatBundles.FlatDifferentialMorphisms
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-! # The geometric Riemann–Hilbert constructions from first integrals -/

noncomputable section
open Set Topology CategoryTheory
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.FlatCharts

section CompactFiber

variable {X B Y : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
  [T2Space B] [CompactlyGeneratedSpace B] [CompactSpace Y] {f : X → B}

/-- A locally trivial bundle with compact fiber over a Hausdorff,
compactly generated base has proper projection. -/
theorem compactFiber_isProperMap (hf : Continuous f)
    (d : ∀ _ : B, Bundle.Trivialization Y f) (covers : ∀ b, b ∈ (d b).baseSet) :
    IsProperMap f := by
  classical
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hf,?_⟩
  intro K hK
  let U : B → Set B := fun b => (d b).baseSet
  have opens (b : B) : IsOpen (U b) := (d b).open_baseSet
  have cover : K ⊆ ⋃ b, U b := fun b _ => mem_iUnion.mpr ⟨b,covers b⟩
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover U opens cover
  obtain ⟨C,hC,hCU,hCK⟩ := hK.finite_compact_cover t U (fun b _ => opens b) ht
  have compactPart (b : B) : IsCompact (f ⁻¹' C b) := by
    let e := d b
    have image : e.toOpenPartialHomeomorph.symm '' (C b ×ˢ (univ : Set Y)) = f ⁻¹' C b := by
      ext x
      constructor
      · rintro ⟨⟨s,y⟩,hs,rfl⟩
        change f (e.toOpenPartialHomeomorph.symm (s,y)) ∈ C b
        rw [e.proj_symm_apply' (hCU b hs.1)]
        exact hs.1
      · intro hx
        have he : x ∈ e.source := e.mem_source.mpr (hCU b hx)
        exact ⟨(f x,(e x).2),⟨hx,mem_univ _⟩,e.symm_apply_mk_proj he⟩
    rw [← image]
    refine ((hC b).prod isCompact_univ).image_of_continuousOn
      (e.toOpenPartialHomeomorph.continuousOn_symm.mono ?_)
    exact fun z hz => e.mem_target.mpr (hCU b hz.1)
  rw [hCK]
  simp only [preimage_iUnion]
  exact t.isCompact_biUnion (fun b _ => compactPart b)

end CompactFiber

universe u
variable {X B Y Z : ComplexManifold.{u}} {f : X.carrier → B.carrier}
  (s : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x)
  (hf : MDifferentiable 𝓘(ℂ,X.model) 𝓘(ℂ,B.model) f)
  (Frobenius : ∀ x, FirstIntegral s Z x)
  (d : ∀ _ : B.carrier, Bundle.Trivialization Y.carrier f)
  (covers : ∀ b, b ∈ (d b).baseSet)
  (forward : ∀ b x, x ∈ (d b).source → MDifferentiableAt 𝓘(ℂ,X.model)
    (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model)) (d b) x)
  (inverse : ∀ b q, q ∈ (d b).target → MDifferentiableAt
    (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model)) 𝓘(ℂ,X.model) (d b).toOpenPartialHomeomorph.symm q)

local notation "P" => plaques_of_firstIntegrals s hf Frobenius
local notation "centers" => fun b => PlaqueAtlas.CenterFiber.ofTrivialization (d b)
  (covers b) (forward b) (inverse b)

/-- The whole-fiber horizontal product atlas comes from the local
Frobenius theorem and completeness for smooth paths. -/
def completeAtlas (complete : PlaqueAtlas.SmoothComplete s) :
    HorizontalProducts X B Y f s B.carrier :=
  (P).val.horizontalProducts_of_smoothComplete s (P).property complete (centers)

/-- The proper case needs no additional completeness hypothesis. -/
def properAtlas (proper : IsProperMap f) : HorizontalProducts X B Y f s B.carrier :=
  (P).val.horizontalProducts_of_proper s (P).property proper (centers)

@[implicit_reducible] def HorizontalProducts.atlasBundle {ι : Type u} {s : ∀ x,
    TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x}
    (A : HorizontalProducts X B Y f s ι) : AtlasBundle B.carrier :=
  ⟨Y,ι,A.core,A.flat,A.fiberHolomorphic⟩

/-- The complete holomorphic connection gives an object in the geometric
monodromy equivalence. -/
def completeAtlasBundle (complete : PlaqueAtlas.SmoothComplete s) : AtlasBundle B.carrier :=
  (completeAtlas s hf Frobenius d covers forward inverse complete).atlasBundle

open Suspension
variable {E Γ : Type u} [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  [ContinuousConstSMul Γ E] {p : E → B.carrier} (cover : IsCoveringMap p)
  (invariant : ∀ a : Γ, ∀ e : E, p (a • e) = p e)
  (frame : (s : B.carrier) → CoverFiber p s)
  (free : ∀ s (a : Γ), a • (frame s).val = (frame s).val → a = 1)
  (transitive : ∀ s (e : CoverFiber p s), ∃ a : Γ, a • (frame s).val = e.val)
  [Nonempty B.carrier] [SimplyConnectedSpace E] [TopologicalSpace Γ] [DiscreteTopology Γ]
  [LocallyPathConnectedSpace B.carrier] [Nonempty Y.carrier] (D : DeckAtlas p invariant)

/-- The actual original complex manifold is biholomorphic to the holonomy
suspension. Inputs beyond the bundle and connection are the pointwise first
integrals of holomorphic Frobenius and a simply connected covering. -/
def completeSuspensionIso (complete : PlaqueAtlas.SmoothComplete s) :=
  (completeAtlas s hf Frobenius d covers forward inverse complete).reconstructedBundleIso
    cover invariant frame free transitive D

/-- Properness discharges the path-completeness input in the same
biholomorphic reconstruction. -/
def properSuspensionIso (proper : IsProperMap f) :=
  (properAtlas s hf Frobenius d covers forward inverse proper).reconstructedBundleIso
    cover invariant frame free transitive D

end NonlinearHodge.PaperGeometry.FlatCharts
