import ComplexFiberBundle.Geometry.HodgeVariation.BlockFiberCharts

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
open SurfaceMarking SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedPoints
open SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas SurfaceMarking.MarkedClassification
open DiskParametrix

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {B : Opens W} {S : Type*} [TopologicalSpace S]

set_option maxHeartbeats 2400000

namespace RelativeCharts
variable (H : RelativeCharts B S) (b : B)

def centered : OpenPartialHomeomorph B W :=
  (chartAt W b).transHomeomorph (Homeomorph.subRight b.val)

theorem centered_holomorphic (a : B) :
    ContMDiffAt 𝓘(ℂ,W) 𝓘(ℂ,W) 1 (centered b) a := by
  have h : ContDiffAt ℂ 1 (centered b ∘ (chartAt W a).symm) (chartAt W a a) := by
    have hm : ContDiffAt ℂ 1 (fun z : W => z - b.val) (chartAt W a a) :=
      contDiffAt_id.sub contDiffAt_const
    apply hm.congr_of_eventuallyEq
    filter_upwards [(chartAt W a).open_target.mem_nhds
      ((chartAt W a).map_source (mem_chart_source W a))] with z hz
    exact congrArg (fun t => t - b.val) ((chartAt W a).right_inv hz)
  exact contMDiffAt_iff.mpr
    ⟨(continuous_subtype_val.sub continuous_const).continuousAt,h.contDiffWithinAt⟩

def translation : (W × ℂ) ≃ₜ (W × ℂ) :=
  (Homeomorph.subRight b.val).prodCongr (Homeomorph.refl ℂ)

theorem shift (p : B × S) (x : Fiber (Prod.fst : B × S → B) b)
    (hx : x.val ∈ (H.E p).source) :
    translation b (H.E p x.val) = (0,H.fiberChart b p x) := by
  have h : (H.E p x.val).1 = b.val := (H.fst _ _ hx).trans (congrArg Subtype.val x.property)
  exact Prod.ext (show (H.E p x.val).1 - b.val = 0 by rw [h, sub_self]) rfl

variable {κ : Type} (a : κ → B × S)

/-- Total-space coordinates recentered over an arbitrary parameter. -/
def trialCover :
    letI := H.fiberCharts b
    RelativeCover (fun i => (H.fiberChart b (a i)).source) W (B × S) :=
  letI := H.fiberCharts b
  { p := centered b ∘ Prod.fst
    m := Subtype.val
    e := fun i => H.fiberChart b (a i)
    E := fun i => (H.E (a i)).transHomeomorph (translation b)
    mem := fun _ _ hx => hx
    center := fun i x hx => H.shift b (a i) x hx
    fst := fun i y hy => congrArg (fun t => t - b.val) (H.fst (a i) y hy)
    hol := by
      intro i j x hi hj
      have h := H.hol (a i) (a j) x.val hi hj
      have hf : AnalyticAt ℂ (translation b).symm (0,H.fiberChart b (a i) x) :=
        (analyticAt_fst.add analyticAt_const).prod analyticAt_snd
      have hg (z : W × ℂ) : AnalyticAt ℂ (translation b) z :=
        (analyticAt_fst.sub analyticAt_const).prod analyticAt_snd
      have hs : (translation b).symm (0,H.fiberChart b (a i) x) = H.E (a i) x.val :=
        (translation b).symm_apply_eq.mpr (H.shift b _ x hi).symm
      exact (hg _).comp (h.comp_of_eq hf hs)
    adapted := fun i x hx => H.adapted b (a i) x hx }

section
variable [CompleteSpace W]

theorem translated_forward (i : κ) (y : B × S) (hy : y ∈ (H.E (a i)).source) :
    letI := H.totalCharts
    ContMDiffAt 𝓘(ℂ,W × ℂ) 𝓘(ℂ,W × ℂ) 1 ((H.E (a i)).transHomeomorph (translation b)) y := by
  let _ := H.totalCharts
  have h := H.hol y (a i) y (H.mem y) hy
  have ht : AnalyticAt ℂ (translation b) ((H.E (a i) ∘ (H.E y).symm) (H.E y y)) :=
    (analyticAt_fst.sub analyticAt_const).prod analyticAt_snd
  exact contMDiffAt_iff.mpr
    ⟨((H.E (a i)).transHomeomorph (translation b)).continuousAt hy,(ht.comp h).contDiffAt.contDiffWithinAt⟩

theorem translated_inverse (i : κ) (z : W × ℂ)
    (hz : z ∈ ((H.E (a i)).transHomeomorph (translation b)).target) :
    letI := H.totalCharts
    ContMDiffAt 𝓘(ℂ,W × ℂ) 𝓘(ℂ,W × ℂ) 1 ((H.E (a i)).transHomeomorph (translation b)).symm z := by
  let _ := H.totalCharts
  let y := ((H.E (a i)).transHomeomorph (translation b)).symm z
  have hi : y ∈ (H.E (a i)).source := ((H.E (a i)).transHomeomorph (translation b)).map_target hz
  have h := H.hol (a i) y y hi (H.mem y)
  have ht : AnalyticAt ℂ (translation b).symm z :=
    (analyticAt_fst.add analyticAt_const).prod analyticAt_snd
  have he : (translation b).symm z = H.E (a i) y :=
    (translation b).symm_apply_eq.mpr (((H.E (a i)).transHomeomorph (translation b)).right_inv hz).symm
  exact contMDiffAt_iff.mpr
    ⟨((H.E (a i)).transHomeomorph (translation b)).continuousAt_symm hz,
      (h.comp_of_eq ht he).contDiffAt.contDiffWithinAt⟩

end

/-- Compactness supplies a finite system of relative coordinates without
any restriction on the universe of the chart indices. -/
theorem regular_trial [FiniteDimensional ℂ W] [CompactSpace S] :
    letI := H.totalCharts
    letI := H.fiberCharts
    RegularTrial W (W × ℂ) (Prod.fst : B × S → B) b := by
  let _ := H.totalCharts
  let _ := H.fiberCharts
  let _ := FiniteDimensional.completeSpace ℂ W
  let V := fun p : B × S => (H.fiberChart b p).source
  have ho (p) : IsOpen (V p) := (H.fiberChart b p).open_source
  have hu : univ ⊆ ⋃ p, V p := fun x _ => mem_iUnion.mpr ⟨x.val,H.mem x.val⟩
  let _ := (mark B S b).compactSpace
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover V ho hu
  let a := fun i => ((Fintype.equivFin t).symm i).val
  refine ⟨W,inferInstance,inferInstance,inferInstance,centered b,
    mem_chart_source W b,sub_self b.val,Eventually.of_forall (centered_holomorphic b),
    Fin (Fintype.card t),fun i => V (a i),H.trialCover b a,fun _ => ho _,?_,rfl,rfl,?_⟩
  · intro x
    obtain ⟨y,hy⟩ := mem_iUnion.mp (ht (mem_univ x))
    obtain ⟨hy,hx⟩ := mem_iUnion.mp hy
    refine ⟨Fintype.equivFin t ⟨y,hy⟩,?_⟩
    simpa only [a,Equiv.symm_apply_apply] using hx
  · intro i x hx
    let e := (H.trialCover b a).E i
    have hi : x.val ∈ (H.E (a i)).source := hx
    have ht : e x.val ∈ e.target := e.map_source hi
    exact ⟨((H.E (a i)).open_source.eventually_mem hi).mono (H.translated_forward b a i),
      (e.open_target.eventually_mem ht).mono (H.translated_inverse b a i)⟩

end RelativeCharts
end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
