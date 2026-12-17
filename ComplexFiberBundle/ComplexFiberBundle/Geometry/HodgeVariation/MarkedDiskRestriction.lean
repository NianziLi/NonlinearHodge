import ComplexFiberBundle.Geometry.HodgeVariation.GlobalDiskRestriction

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

open TopologicalSpace

variable {U : Type*} [TopologicalSpace U] (M : ComplexBase U)
    (W : Opens U)

private theorem restricted_change (i : ↥W) (j : U)
    (x : Coord (M.dim i.val)) (hx : x ∈ ((M.c i.val).subtypeRestr (show Nonempty ↥W from ⟨i⟩)).target)
    (hy : (((M.c i.val).subtypeRestr (show Nonempty ↥W from ⟨i⟩)).symm x).val ∈ (M.c j).source) :
    DifferentiableAt ℂ (fun z => M.c j
      (((M.c i.val).subtypeRestr (show Nonempty ↥W from ⟨i⟩)).symm z).val) x := by
  let hn : Nonempty ↥W := ⟨i⟩
  let a := M.c i.val
  have he : ∀ᶠ z in 𝓝 x, ((a.subtypeRestr hn).symm z).val = a.symm z :=
    ((a.subtypeRestr hn).open_target.eventually_mem hx).mono
      fun _ hz => a.subtypeRestr_symm_apply hn hz
  have h : a.symm x ∈ (M.c j).source := by rw [← he.self_of_nhds]; exact hy
  apply (M.change i.val j x (a.subtypeRestr_target_subset hn hx) h).congr_of_eventuallyEq
  exact he.mono fun _ hz => congrArg (M.c j) hz

def restrictedBase : ComplexBase ↥W where
  dim t := M.dim t.val
  c t := (M.c t.val).subtypeRestr (show Nonempty ↥W from ⟨t⟩)
  mem t := by rw [OpenPartialHomeomorph.subtypeRestr_source]; exact M.mem _
  change i j x hx hy := by
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hy
    exact restricted_change M W i j.val x hx hy

theorem restricted_hol : ComplexBase.Hol (restrictedBase M W) M Subtype.val :=
  ⟨continuous_subtype_val, fun i j x hx hy => restricted_change M W i j x hx hy⟩

theorem restricted_plots (P : DeRhamCharts.Parameter) (q : P.Pts → ↥W)
    (h : M.plots P (fun t => (q t).val)) :
    (restrictedBase M W).plots P q := by
  refine ⟨h.1.subtype_mk (fun t => (q t).property),?_⟩
  intro t i hi
  change q t ∈ ((M.c i.val).subtypeRestr (show Nonempty ↥W from ⟨i⟩)).source at hi
  rw [OpenPartialHomeomorph.subtypeRestr_source] at hi
  exact h.2 t i.val hi

variable [TopologicalSpace ↥(smoothClasses.{u,v} o)]
    [ChartedSpace (Coord (3*g-3)) ↥(smoothClasses.{u,v} o)]
    [IsManifold 𝓘(ℂ,Coord (3*g-3)) 1 ↥(smoothClasses.{u,v} o)]

theorem TeichAtlas.disk_restriction (T : TeichAtlas.{u,v} o g)
    {M : ComplexBase U} (Φ : U → ↥(smoothClasses.{u,v} o))
    (hΦ : ComplexBase.Hol M (manifoldBase _ (3*g-3)) Φ)
    (s : U) :
    ∃ (A : UnifiedDiskPatch.{u,v} o g) (W : Opens U) (hs : s ∈ W),
      ComplexBase.Hol (restrictedBase M W) M Subtype.val ∧
      (∀ (P : DeRhamCharts.Parameter) (q : P.Pts → ↥W), M.plots P (fun t => (q t).val) →
        (restrictedBase M W).plots P q) ∧
      ∃! φ : ↥W → A.R.base, ComplexBase.Hol (restrictedBase M W)
        (manifoldBase _ (3*g-3)) φ ∧ φ ⟨s,hs⟩ = A.R.origin ∧
        ∀ t, diskClass A (φ t) = Φ t.val := by
  obtain ⟨A,V,hV,hs,hA,h⟩ := T.local_disk Φ hΦ s
  let W : Opens U := ⟨V,hV⟩
  obtain ⟨φ,⟨hp,hq⟩,hu⟩ := h _ (restricted_hol M W)
  refine ⟨A,W,hs,restricted_hol M W,restricted_plots M W,
    φ,⟨hp,?_,hq⟩,fun ψ hψ => hu ψ ⟨hψ.1,hψ.2.2⟩⟩
  obtain ⟨e,_,_,ht,hw⟩ := T.disk A
  have he (z : A.R.base) : e (diskClass A z) = z.val := by
    rw [← hw z]
    exact e.right_inv (by rw [ht]; exact z.property)
  exact Subtype.ext ((he _).symm.trans
    ((congrArg e ((hq ⟨s,hs⟩).trans hA.symm)).trans (he A.R.origin)))

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
end
