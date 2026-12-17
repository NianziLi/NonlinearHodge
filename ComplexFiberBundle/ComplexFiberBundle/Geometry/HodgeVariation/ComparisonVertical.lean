import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonSection

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}



variable (p : D → S) (C : GeometricChart plots) (x : C.D.Pts) (s : S)

/-- Coordinate domain of the actual fixed Dolbeault fiber. -/
def dolSlice : Set (Coord C.D.dim) :=
  {z | ∃ t : C.D.Pts, t.val = z ∧ p (C.c t) = s}

def dolProjection (A : SmoothProjectiveCurves f) : Coord C.D.dim → Coord (A.baseDimension s) := by
  classical
  exact fun z => if hz : z ∈ C.D.region then
    Common.lin _ ((A.localChart s).e (p (C.c ⟨z,hz⟩))) else 0

theorem projection_val (A : SmoothProjectiveCurves f) (t : C.D.Pts) :
    dolProjection p C s A t.val = Common.lin _ ((A.localChart s).e (p (C.c t))) := by
  simp only [dolProjection,dite_eq_left t.property]

theorem dol_regular (A : SmoothProjectiveCurves f) (hx : p (C.c x) = s)
    (hp : BasePlot A C.D (fun t => p (C.c t))) :
    let P := dolProjection p C s A
    P x.val = 0 ∧ ContDiffAt ℝ 1 P x.val ∧
      ∀ᶠ z in 𝓝 x.val, z ∈ dolSlice p C s ↔ P z = 0 := by
  let a := A.localChart s
  let e := Common.lin (A.baseDimension s)
  have hm : p (C.c x) ∈ a.e.source := by rw [hx];exact a.mem
  obtain ⟨g,hg,he⟩ := hp.2 x s hm
  have he' : dolProjection p C s A =ᶠ[𝓝 x.val] (fun z => e (g z)) := by
    have hh := C.openD.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds he
    filter_upwards [hh] with z hz
    obtain ⟨t,ht,rfl⟩ := hz
    rw [projection_val,ht]
  refine ⟨?_,?_,?_⟩
  · rw [projection_val,hx,(A.localChart s).center,map_zero]
  · obtain ⟨U,hU,ho,hm⟩ := _root_.mem_nhds_iff.mp hg
    have hv := NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_analyticOnNhd
      ho (show DifferentiableOn ℂ g U from fun z hz => (hU hz).differentiableWithinAt)
    have h : ContDiffAt ℂ 1 (fun z => e (g z)) x.val := e.contDiff.contDiffAt.comp x.val ((hv x.val hm).contDiffAt)
    exact (h.restrict_scalars ℝ).congr_of_eventuallyEq he'
  · have hh := C.openD.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds
      (hp.1.continuousAt.eventually (a.e.open_source.eventually_mem hm))
    filter_upwards [hh] with z hz
    obtain ⟨t,ht,rfl⟩ := hz
    constructor
    · rintro ⟨v,hv,h⟩
      rw [← hv,projection_val,h,a.center,map_zero]
    · intro h
      refine ⟨t,rfl,a.e.injOn ht a.mem ?_⟩
      apply (Common.lin (A.baseDimension s)).injective
      rw [a.center,map_zero]
      exact (projection_val p C s A t).symm.trans h

theorem dol_speeds (A : SmoothProjectiveCurves f) (hx : p (C.c x) = s)
    (hp : BasePlot A C.D (fun t => p (C.c t)))
    (hs : LocalSection p C x A s) :
    let P := (fderiv ℝ (dolProjection p C s A) x.val).toLinearMap
    (∀ v, v ∈ P.ker ↔ Speed (dolSlice p C s) x.val v) ∧
    Module.finrank ℝ (Coord C.D.dim) =
      Module.finrank ℝ (Coord (A.baseDimension s)) + Module.finrank ℝ P.ker := by
  intro P
  obtain ⟨h₀,hd,he⟩ := dol_regular p C x s A hx hp
  obtain ⟨k,hk,hdk,he'⟩ := hs
  have e : id =ᶠ[𝓝 (0 : Coord (A.baseDimension s))] dolProjection p C s A ∘ k := by
    filter_upwards [he'] with z hz
    obtain ⟨a,ha,h⟩ := hz
    rw [Function.comp_apply,← ha,projection_val]
    exact h.symm
  have hf := (hd.differentiableAt one_ne_zero).hasFDerivAt
  have hr : ∀ z, P (fderiv ℝ k 0 z) = z := by
    rw [← hk] at hf
    have hc := hf.comp 0 hdk.hasFDerivAt
    rw [hk] at hc
    exact fun z => DFunLike.congr_fun ((hc.congr_of_eventuallyEq e).unique (hasFDerivAt_id _)) z
  constructor
  · intro v
    constructor
    · intro hv
      obtain ⟨γ,hγ,hg,hz⟩ := vertical_path hd h₀ (fderiv ℝ k 0) hr hv
      have ht : Tendsto γ (𝓝 0) (𝓝 x.val) := hγ ▸ hg.continuousAt.tendsto
      refine ⟨γ,hγ,hg,?_⟩
      filter_upwards [ht.eventually he,hz] with t h h'
      exact h.mpr h'
    · rintro ⟨γ,hγ,hg,hz⟩
      have ht : Tendsto γ (𝓝 0) (𝓝 x.val) := hγ ▸ hg.continuousAt.tendsto
      have eq : (fun _ : ℝ => (0 : Coord (A.baseDimension s))) =ᶠ[𝓝 0]
          dolProjection p C s A ∘ γ := by
        filter_upwards [ht.eventually he,hz] with t h h'
        exact (h.mp h').symm
      have hc := hf.comp_hasDerivAt_of_eq 0 hg hγ.symm
      exact (hc.congr_of_eventuallyEq eq).unique (hasDerivAt_const _ _)
  · have h := P.finrank_range_add_finrank_ker
    have he : LinearMap.range P = ⊤ := LinearMap.range_eq_top.mpr (fun z => ⟨_,hr z⟩)
    rw [he,finrank_top] at h
    exact h.symm

theorem flat_speeds (B : QuotientChart L (curveCoordinates A)) (y : B.D.Pts)
    (v : Coord B.D.dim) :
    FiberVelocity B s y v ↔ Speed (slice B s) y.val v := by
  classical
  constructor
  · rintro ⟨γ,hγ,hg,hz⟩
    exact ⟨fun t => (γ t).val,congrArg Subtype.val hγ,hg,
      hz.mono fun t h => ⟨γ t,rfl,h⟩⟩
  · rintro ⟨γ,hγ,hg,hz⟩
    let c := fun t => if h : γ t ∈ B.D.region then (⟨γ t,h⟩ : B.D.Pts) else y
    have he : ∀ᶠ t in 𝓝 (0:ℝ), (c t).val = γ t ∧ (B.c (c t)).1 = s := by
      filter_upwards [hz] with t ht
      obtain ⟨b,hb,h⟩ := ht
      have hc : c t = b := by simp [c,← hb,b.property]
      exact ⟨by rw [hc,hb],by rw [hc,h]⟩
    exact ⟨c,Subtype.ext (he.self_of_nhds.1.trans hγ),
      hg.congr_of_eventuallyEq (he.mono fun _ h => h.1),he.mono fun _ h => h.2⟩


end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
