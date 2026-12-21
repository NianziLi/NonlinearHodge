import NonlinearBKNMorphism.Geometry.HodgeVariation.SeparatedMarkedTotalSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

open MarkedSeparation

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {V L ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup L] [NormedSpace ℂ L]
  (F : ι → Patch.{u,v} V o) [∀ i, ChartedSpace L (F i).X]

variable [∀ i, T2Space (F i).X] [∀ i, IsManifold 𝓘(ℂ,L) 1 (F i).X]
  [∀ i, Finite (F i).G] [CompactSpace S] [T2Space S] {g : ℕ}

/-- Classification from unmarked deformation families. The base and
total space, their Hausdorff complex atlases and the projection are
constructed before quantifying over test families. The test condition
is local induction by an unmarked central family with no prescribed
mapping class and no agreement between the inductions. -/
theorem construct_marked_family (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hc : Centers F) (ext : TotalExtends L F)
    (hp : ∀ i, ContMDiff 𝓘(ℂ,L) 𝓘(ℂ,V) 1 (F i).p)
    (charts : ∀ i, MovingCharts (family (F i)))
    (P : ∀ i, Gauge (F i).D S)
    (h : ∀ i j, Invariant (family (F i)) (family (F j)) (P i) (P j)) :
    ∃ (_tb : TopologicalSpace ↥(smoothClasses.{u,v} o))
      (_cb : ChartedSpace V ↥(smoothClasses.{u,v} o))
      (_tt : TopologicalSpace (TotalSpace.{u,v} o))
      (_ct : ChartedSpace L (TotalSpace.{u,v} o)),
      T2Space ↥(smoothClasses.{u,v} o) ∧ IsManifold 𝓘(ℂ,V) 1 ↥(smoothClasses.{u,v} o) ∧
      T2Space (TotalSpace.{u,v} o) ∧ IsManifold 𝓘(ℂ,L) 1 (TotalSpace.{u,v} o) ∧
      ContMDiff 𝓘(ℂ,L) 𝓘(ℂ,V) 1 (base.{u,v} o) ∧
      (∀ i a, LocalModel L (chartPoint (F i) a)) ∧
      (∀ i a, ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) 1 (parameter (F i) a)) ∧
      ∀ (W K B : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W]
        [NormedAddCommGroup K] [NormedSpace ℂ K] [TopologicalSpace B] [ChartedSpace W B]
        [IsManifold 𝓘(ℝ,W) ∞ B] (Y : Type u) [TopologicalSpace Y] [ChartedSpace K Y]
        (p : Y → B) [∀ z, ChartedSpace ℂ (Fiber p z)]
        (hx : ∀ z, ComplexAtlas (Fiber p z)) (m : ∀ z, S ≃ₜ Fiber p z),
        ContMDiff 𝓘(ℂ,K) 𝓘(ℂ,W) 1 p → LocalInduction W K L m F →
          ∃! φ : B → ↥(smoothClasses.{u,v} o), ContMDiff 𝓘(ℂ,W) 𝓘(ℂ,V) 1 φ ∧
            ∃! e, MarkedIso W K L hx m φ e := by
  obtain ⟨tb,cb,htb,hmb,hB⟩ :=
    hausdorff_marked_classes F hg h2 hc (extends_of_total F ext) charts P h
  obtain ⟨tt,ct,hmt,hT⟩ := total_manifold F hg h2 hc (fun i => (hp i).continuous) ext
  have hh := projection_holomorphic hc hp hT (fun i a => (hB i a).1)
  have htt := total_separated F hg h2 hc hh.continuous hT
  refine ⟨tb,cb,tt,ct,htb,hmb,htt,hmt,hh,hT,fun i a => (hB i a).1,?_⟩
  intro W K B _ _ _ _ _ _ _ Y _ _ p _ hx m hp' hind
  exact classify_by_centers hg h2 hT (fun i a => (hB i a).1) hx hind hp'

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end
