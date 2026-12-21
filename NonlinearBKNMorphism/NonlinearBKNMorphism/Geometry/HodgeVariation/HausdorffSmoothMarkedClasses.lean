import NonlinearBKNMorphism.Geometry.HodgeVariation.ClosedParameterEquality
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  [CompactSpace S] [T2Space S] {g : ℕ}
  {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (F : ι → Patch.{u,v} V o) [∀ i, T2Space (F i).X] [∀ i, Finite (F i).G]

/-- Separation of the smooth marked class space. The additional input
is local continuous variation of holomorphic coordinates, finiteness of
the orbit groups, Hausdorff total spaces, and invariant moving distances
on the unmarked fibers. Neither a proper Isom space nor closedness of
the marked relation is assumed. -/
theorem hausdorff_marked_classes
    (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hc : Centers F) (ext : ∀ i j, Extends V V o (F i).m (F j).m)
    (charts : ∀ i, MovingCharts (family (F i)))
    (P : ∀ i, Gauge (F i).D S)
    (h : ∀ i j, Invariant (family (F i)) (family (F j)) (P i) (P j)) :
    ∃ (_t : TopologicalSpace ↥(smoothClasses.{u,v} o))
      (_c : ChartedSpace V ↥(smoothClasses.{u,v} o)),
      T2Space ↥(smoothClasses.{u,v} o) ∧
      IsManifold 𝓘(ℂ,V) 1 ↥(smoothClasses.{u,v} o) ∧
      ∀ (i : ι) (a : DirectDiffeo o), ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) 1 (parameter (F i) a) ∧
        ∃ f : OpenPartialHomeomorph ↥(smoothClasses.{u,v} o) V,
          f ∈ atlas V ↥(smoothClasses.{u,v} o) ∧ f.source = range (parameter (F i) a) ∧
          f.target = ((F i).D : Set V) ∧ ∀ z : (F i).D, f.symm z.val = parameter (F i) a z := by
  obtain ⟨hr,hcover⟩ := atlas_from_centers F hg h2 hc ext
  have cov : ∀ c : ↥(smoothClasses.{u,v} o), ∃ k : ι × DirectDiffeo o,
      c ∈ range (parameter (F k.1) k.2) := by
    intro c
    obtain ⟨i,a,he⟩ := hcover c
    exact ⟨(i,a),(F i).center,he⟩
  obtain ⟨t,c,ht,hm,ha⟩ := hausdorff_atlas hr cov (fun i j =>
    parameter_equality_closed (F i.1) (F j.1) (P i.1) (P j.1) hg h2
      (charts i.1) (charts j.1) (ext i.1 j.1) (h i.1 j.1) i.2 j.2)
  exact ⟨t,c,ht,hm,fun i a => ha (i,a)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end
