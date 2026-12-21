import NonlinearBKNMorphism.Geometry.ComplexBundles.ComplexFiberBundle
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Properness of a bundle with compact typical fiber

In a real bundle trivialization, a neighborhood of an entire fiber
contains a smaller tube about that fiber. The closedness of the first
projection gives this tube even when the typical fiber is empty.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Coupling.Global

universe u v w z

section RealBundle

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace (B × V) X]
  [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y] [CompactSpace Y]

/-- For a continuous projection the real local trivializations suffice
to prove properness. No surjectivity or connectedness is needed. -/
theorem proper_of_compact_trivializations {f : X → S} (hf : Continuous f)
    (localData : ∀ s : S, ∃ (U : Set S) (e : OpenPartialHomeomorph X (S × Y)),
      s ∈ U ∧ SmoothTrivialization (B := B) (V := V) f U e) :
    IsProperMap f := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hf,?_,?_⟩
  · intro C hC
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro s hs
    obtain ⟨U,e,hu,tr⟩ := localData s
    let W := e.target ∩ e.symm ⁻¹' Cᶜ
    have hw : IsOpen W :=
      e.symm.continuousOn.isOpen_inter_preimage e.open_target hC.isOpen_compl
    have ho : IsOpen (Prod.fst '' Wᶜ)ᶜ :=
      (isClosedMap_fst_of_compactSpace _ hw.isClosed_compl).isOpen_compl
    have hmem : s ∈ (Prod.fst '' Wᶜ)ᶜ := by
      rintro ⟨⟨s,y⟩,hsy,rfl⟩
      have ht : (s,y) ∈ e.target := by rw [tr.target_eq]; exact ⟨hu,mem_univ _⟩
      apply hsy
      refine ⟨ht,fun h => hs ⟨e.symm (s,y),h,?_⟩⟩
      rw [← tr.over_base _ (e.map_target ht), e.right_inv ht]
    refine Filter.mem_of_superset ((tr.open_base.inter ho).mem_nhds ⟨hu,hmem⟩) ?_
    rintro t ⟨ht,hout⟩ ⟨x,hx,rfl⟩
    have he : x ∈ e.source := by rw [tr.source_eq]; exact ht
    refine hout ⟨e x,?_,tr.over_base x he⟩
    intro hx'
    exact hx'.2 (show e.symm (e x) ∈ C by rwa [e.left_inv he])
  · intro s
    obtain ⟨U,e,hu,tr⟩ := localData s
    let j := fun y : Y => e.symm (s,y)
    have ht (y : Y) : (s,y) ∈ e.target := by rw [tr.target_eq]; exact ⟨hu,mem_univ _⟩
    have hc : Continuous j :=
      continuousOn_univ.mp (e.symm.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun y _ => ht y))
    have he : f ⁻¹' {s} = range j := by
      ext x
      change f x = s ↔ ∃ y, e.symm (s,y) = x
      constructor
      · intro hx
        have hx' : x ∈ e.source := by rw [tr.source_eq,mem_preimage,hx]; exact hu
        refine ⟨(e x).2,?_⟩
        rw [← hx, ← tr.over_base x hx', Prod.mk.eta, e.left_inv hx']
      · rintro ⟨y,rfl⟩
        rw [← tr.over_base _ (e.map_target (ht y)), e.right_inv (ht y)]
    rw [he]
    exact isCompact_range hc

end RealBundle

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]

/-- A complex fiber bundle with compact typical fiber is proper. -/
theorem proper_of_compact (P : ComplexFiberBundleOver B V X S Y) [CompactSpace Y] :
    IsProperMap P.f :=
  proper_of_compact_trivializations P.smooth.continuous P.locallyTrivial

end NonlinearBKNMorphism.Coupling.Global

