import ComplexFiberBundle.Geometry.HodgeVariation.ExtendFromMarkedCenters

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {V L : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup L] [NormedSpace ℂ L]

  [CompactSpace S] [T2Space S] {g : ℕ} {ι : Type*} (F : ι → Patch.{u,v} V o)

open MarkedSeparation

namespace DirectCenters

omit [NormedSpace ℂ V] in
theorem centers_cover (hc : DirectCenters F)
    (c : ↥(smoothClasses o)) :
    ∃ (i : ι) (a : DirectDiffeo o), parameter (F i) a (F i).center = c := by
  obtain ⟨C,hC,he⟩ := c.property
  let _ := C.mark.compactSpace
  let _ := C.mark.t2Space
  obtain ⟨i,f,hf,hi⟩ := hc C.X C.atlas C.mark hC
  obtain ⟨a,ha⟩ := covers_center (F i).analytic ((F i).direct (F i).center) hC f hf hi
  exact ⟨i,a,Subtype.ext (ha.symm.trans he)⟩

theorem atlas_from_centers {g : ℕ} (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hc : DirectCenters F) (ext : ∀ i j, Extends V V o (F i).m (F j).m) :
    Realized (D := fun k : ι × DirectDiffeo o => (F k.1).D)
      (fun k => parameter (F k.1) k.2) ∧
    ∀ c : ↥(smoothClasses.{u,v} o), ∃ (i : ι) (a : DirectDiffeo o),
      parameter (F i) a (F i).center = c := by
  refine ⟨?_,centers_cover F hc⟩
  refine realize (D := fun k : ι × DirectDiffeo o => (F k.1).D) (fun k => (F k.1).center) _ (fun k => parameter_injective (F k.1) hg h2 k.2)
    ?_ (regular_parameters F hg h2 ext)
  intro c
  obtain ⟨i,a,h⟩ := centers_cover F hc c
  exact ⟨(i,a),(F i).center,h⟩

variable [∀ i, T2Space (F i).X]

theorem intrinsic_hausdorff_atlas
    (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hc : DirectCenters F) (ext : ∀ i j, Extends V V o (F i).m (F j).m)
    (charts : ∀ i, MovingCharts (family (F i)))
    :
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
    IsomSpace.parameter_equality_closed (F i.1) (F j.1) hg h2
      (charts i.1) (charts j.1) (ext i.1 j.1) i.2 j.2)
  exact ⟨t,c,ht,hm,fun i a => ha (i,a)⟩

omit [NormedSpace ℂ V] in
theorem chartPoint_cover (F : ι → Patch.{u,v} V o) (hc : DirectCenters F) (w : TotalSpace.{u,v} o) :
    ∃ k : ι × DirectDiffeo o, w ∈ range (chartPoint (F k.1) k.2) := by
  obtain ⟨i,a,he⟩ := centers_cover F hc (base o w)
  obtain ⟨y,_,hy⟩ := range_chartPoint (F i) a w _ he
  exact ⟨(i,a),y,hy⟩

variable [∀ i, ChartedSpace L (F i).X]

section
variable [∀ i, IsManifold 𝓘(ℂ,L) 1 (F i).X]
omit [∀ i, T2Space (F i).X] in
theorem total_manifold (hg : HasGenus S g) (h2 : 2 ≤ g) (hc : DirectCenters F)
    (hp : ∀ i, Continuous (F i).p) (ext : TotalExtends L F) :
    ∃ (_t : TopologicalSpace (TotalSpace.{u,v} o)) (_c : ChartedSpace L (TotalSpace.{u,v} o)),
      IsManifold 𝓘(ℂ,L) 1 (TotalSpace.{u,v} o) ∧
      ∀ i a, LocalModel L (chartPoint (F i) a) := by
  let X := fun k : ι × DirectDiffeo o => (F k.1).X
  let _ : ∀ k, TopologicalSpace (X k) := fun k => (F k.1).topo
  let _ : ∀ k, ChartedSpace L (X k) := fun k =>
    (inferInstance : ChartedSpace L (F k.1).X)
  let _ : ∀ k, IsManifold 𝓘(ℂ,L) 1 (X k) := fun k =>
    (inferInstance : IsManifold 𝓘(ℂ,L) 1 (F k.1).X)
  obtain ⟨t,c,hm,he⟩ := join_manifolds (X := X)
    (fun k => chartPoint (F k.1) k.2) (join_points F hp ext)
    (fun k => chartPoint_injective hg h2 (F k.1) k.2) (chartPoint_cover F hc)
  exact ⟨t,c,hm,fun i a => he (i,a)⟩
end

section
variable [TopologicalSpace ↥(smoothClasses.{u,v} o)]
  [TopologicalSpace (TotalSpace.{u,v} o)] [ChartedSpace L (TotalSpace.{u,v} o)]

variable [ChartedSpace V ↥(smoothClasses.{u,v} o)] in
omit [∀ i, T2Space (F i).X] in
theorem projection_holomorphic (hc : DirectCenters F)
    (hp : ∀ i, ContMDiff 𝓘(ℂ,L) 𝓘(ℂ,V) 1 (F i).p)
    (hF : ∀ i a, LocalModel L (chartPoint (F i) a))
    (hB : ∀ i a, ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) 1 (parameter (F i) a)) :
    ContMDiff 𝓘(ℂ,L) 𝓘(ℂ,V) 1 (base.{u,v} o) := by
  intro w
  obtain ⟨⟨i,a⟩,z,rfl⟩ := chartPoint_cover F hc w
  obtain ⟨r,_,hr⟩ := (hF i a).2 z
  apply (((hB i a).comp (hp i) _).comp _ hr.self_of_nhds.1).congr_of_eventuallyEq
  filter_upwards [hr] with x hx
  exact congrArg (base o) hx.2.symm

variable [T2Space ↥(smoothClasses.{u,v} o)] in
omit [NormedSpace ℂ V] in
theorem total_separated (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hc : DirectCenters F) (hb : Continuous (base.{u,v} o))
    (hF : ∀ i a, LocalModel L (chartPoint (F i) a)) : T2Space (TotalSpace.{u,v} o) := by
  constructor
  intro w z hwz
  by_cases h : base o w = base o z
  · obtain ⟨i,a,he⟩ := centers_cover F hc (base o w)
    obtain ⟨x,_,hx⟩ := range_chartPoint (F i) a w _ he
    obtain ⟨y,_,hy⟩ := range_chartPoint (F i) a z _ (he.trans h)
    have hxy : x ≠ y := fun hxy => hwz (hx.symm.trans ((congrArg _ hxy).trans hy))
    obtain ⟨U,V,hU,hV,hx',hy',hd⟩ := t2_separation hxy
    let c := chartPoint (F i) a
    exact ⟨c '' U,c '' V,(hF i a).open _ hU,(hF i a).open _ hV,
      ⟨x,hx',hx⟩,⟨y,hy',hy⟩,Set.disjoint_image_of_injective (chartPoint_injective hg h2 _ _) hd⟩
  · obtain ⟨U,V,hU,hV,hw,hz,hd⟩ := t2_separation h
    exact ⟨_,_,hU.preimage hb,hV.preimage hb,hw,hz,hd.preimage (base o)⟩
end

end DirectCenters

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end
