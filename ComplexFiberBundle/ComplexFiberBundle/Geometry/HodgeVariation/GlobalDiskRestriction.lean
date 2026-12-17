import ComplexFiberBundle.Geometry.HodgeVariation.TeichDiskAtlas

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold ContinuousMap
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.ProductComparison
open MarkedClassification MarkedPoints MarkedSeparation MarkedGluing
open DiskParametrix
open ChartedSpace IsManifold
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u v

variable {Q : Type v} [TopologicalSpace Q] [ChartedSpace Plane Q]
    {o : SurfaceOrientation Q} {g : ℕ}

variable [TopologicalSpace ↥(smoothClasses.{u,v} o)]
    [ChartedSpace (Coord (3*g-3)) ↥(smoothClasses.{u,v} o)]
    [IsManifold 𝓘(ℂ,Coord (3*g-3)) 1 ↥(smoothClasses.{u,v} o)]
    (T : TeichAtlas.{u,v} o g)

include T in
theorem TeichAtlas.into_disk (A : UnifiedDiskPatch.{u,v} o g)
    {U : Type*} [TopologicalSpace U] {M : ComplexBase U}
    (Φ : U → ↥(smoothClasses.{u,v} o))
    (hΦ : ComplexBase.Hol M (manifoldBase _ (3*g-3)) Φ)
    (hV : ∀ t, Φ t ∈ range (diskClass A)) :
    ∃! φ : U → A.R.base, ComplexBase.Hol M (manifoldBase _ (3*g-3)) φ ∧
      ∀ t, diskClass A (φ t) = Φ t := by
  obtain ⟨e,he,hs,ht,hw⟩ := T.disk A
  have eh (z : A.R.base) : e (diskClass A z) = z.val := by
    rw [← hw z]
    exact e.right_inv (by rw [ht]; exact z.property)
  choose φ hφ using (show ∀ t, ∃ z, diskClass A z = Φ t from hV)
  have hv (t : U) : e (Φ t) = (φ t).val := by rw [← hφ t]; exact eh _
  have hin (t : U) : Φ t ∈ e.source := by rw [hs]; exact hV t
  let Z := Coord (3*g-3)
  refine ⟨φ,⟨⟨?_,?_⟩,hφ⟩,?_⟩
  · apply continuous_induced_rng.mpr
    change Continuous (fun t => (φ t).val)
    rw [← funext hv]
    exact e.continuousOn.comp_continuous hΦ.1 hin
  · intro i j x hx _
    let a := Φ ((M.c i).symm x)
    let b := chartAt Z a
    have hm : a ∈ b.source := mem_chart_source _ _
    have hy : b.symm (b a) ∈ e.source := by rw [b.left_inv hm]; exact hin _
    have hb : ContMDiffAt 𝓘(ℂ,Z) 𝓘(ℂ,Z) 1 b.symm (b a) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
        (chart_mem_atlas _ a)) (b.map_source hm)
    have hk : ContMDiffAt 𝓘(ℂ,Z) 𝓘(ℂ,Z) 1 e (b.symm (b a)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hy
    have hd : DifferentiableAt ℂ (e ∘ b.symm) (b a) :=
      (contMDiffAt_iff_contDiffAt.mp (hk.comp (b a) hb)).differentiableAt (by simp)
    let f := fun z => Φ ((M.c i).symm z)
    have hf : DifferentiableAt ℂ (fun z => b (f z)) x := hΦ.2 i a x hx hm
    have hc : ContinuousAt f x := hΦ.1.continuousAt.comp ((M.c i).continuousAt_symm hx)
    apply (hd.comp (f := fun z => b (f z)) x hf).congr_of_eventuallyEq
    filter_upwards [hc.eventually (b.open_source.eventually_mem hm)] with z hz
    change (φ ((M.c i).symm z)).val = e (b.symm (b (f z)))
    rw [b.left_inv hz]
    exact (hv _).symm
  · intro ψ hψ
    funext t
    apply Subtype.ext
    rw [← eh (ψ t),hψ.2 t,hv]

include T in
theorem TeichAtlas.local_disk
    {U : Type*} [TopologicalSpace U] {M : ComplexBase U}
    (Φ : U → ↥(smoothClasses.{u,v} o))
    (hΦ : ComplexBase.Hol M (manifoldBase _ (3*g-3)) Φ)
    (s : U) :
    ∃ (A : UnifiedDiskPatch.{u,v} o g) (W : Set U), IsOpen W ∧ s ∈ W ∧
      diskClass A A.R.origin = Φ s ∧
      ∀ R : ComplexBase ↥W, ComplexBase.Hol R M Subtype.val →
        ∃! φ : W → A.R.base, ComplexBase.Hol R (manifoldBase _ (3*g-3)) φ ∧
          ∀ t, diskClass A (φ t) = Φ t.val := by
  obtain ⟨A,hA⟩ := T.cover (Φ s)
  obtain ⟨e,_,he,_⟩ := T.disk A
  refine ⟨A,Φ ⁻¹' range (diskClass A),?_,⟨A.R.origin,hA⟩,hA,?_⟩
  · rw [← he]
    exact e.open_source.preimage hΦ.1
  · intro R hr
    exact T.into_disk A _ (compose_hol hΦ hr) (fun t => t.property)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
end
