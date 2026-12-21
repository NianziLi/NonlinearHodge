import NonlinearBKNMorphism.Geometry.ClassicalBundles.AdComparison
import NonlinearBKNMorphism.Geometry.AssociatedBundles.CurvatureCorrespondence

/-!
# The gauge of a local principal section

Use the same local section and based coordinates to evaluate the
principal curvature of Lemma 2.32 of the associated bundle calculation.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle


namespace NonlinearBKNMorphism.ClassicalBundles.Principal

universe u

variable {G S : ComplexManifold.{u}} [Group G.carrier]
  {P E : Type u} [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P E)

open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Subfibrations.Associated

local notation "B" => 𝓘(ℝ,S.model)
local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,G.model)
local notation "L" => ModelWithCorners.prod B K
local notation "C" => 𝓘(ℂ,G.model)

attribute [local instance] baseReal

variable (Ω : PrincipalConnection D) (s : S.carrier) (i : Frame D s)

private def sectionCoords (z : S.model) : E :=
  chartAt E (i.sec s) (i.sec (decode S s z))

private theorem frame_near :
    ∀ᶠ z in 𝓝 (0 : S.model), decode S s z ∈ i.dom ∧
      i.sec (decode S s z) ∈ (chartAt E (i.sec s)).source := by
  have ht : Tendsto (decode S s) (𝓝 0) (𝓝 s) := by
    simpa only [decode_zero] using
      (decode_hol S (zero_mem_centeredTarget S s)).continuousAt.tendsto
  have hs := i.smooth_sec.continuousOn.continuousAt (i.open_dom.mem_nhds i.mem)
  exact (ht.eventually (i.open_dom.eventually_mem i.mem)).and
    (ht.eventually (hs.eventually ((chartAt E (i.sec s)).open_source.eventually_mem
      (mem_chart_source _ _))))

private theorem sectionCoords_smooth :
    ∀ᶠ z in 𝓝 (0 : S.model), ContDiffAt ℝ ∞ (sectionCoords D s i) z := by
  let _ := D.smoothTotal
  filter_upwards [frame_near D s i,(centeredTarget_open S s).eventually_mem
    (zero_mem_centeredTarget S s)] with z hz he
  have hd : ContMDiffAt B B ∞ (decode S s) z := by
    have h₁ : ContMDiffOn B B ∞ (chartAt S.model s).symm (chartAt S.model s).target :=
      contMDiffOn_chart_symm
    have h₂ : ContDiffAt ℝ ∞ (fun y : S.model => y + chartAt S.model s s) z :=
      contDiffAt_id.add contDiffAt_const
    exact (h₁.contMDiffAt ((chartAt S.model s).open_target.mem_nhds he)).comp z h₂.contMDiffAt
  have hs := i.smooth_sec.contMDiffAt (i.open_dom.mem_nhds hz.1)
  have hc : ContMDiffOn J J ∞ (chartAt E (i.sec s)) (chartAt E (i.sec s)).source :=
    contMDiffOn_chart
  exact ((hc.contMDiffAt ((chartAt E (i.sec s)).open_source.mem_nhds hz.2)).comp z
    (hs.comp z hd)).contDiffAt

private theorem sectionCoords_germ :
    (chartAt E (i.sec s)).symm ∘ sectionCoords D s i =ᶠ[𝓝 0] i.sec ∘ decode S s :=
  (frame_near D s i).mono fun _ h => (chartAt E (i.sec s)).left_inv h.2

def frameGauge : Gauge D where
  i := ⟨s,chartAt S.model s s⟩
  p := i.sec s
  coord := sectionCoords D s i
  x := 0
  base_mem := zero_mem_centeredTarget S s
  target_mem := (chartAt E (i.sec s)).map_source (frame_near D s i).self_of_nhds.2
  smooth := sectionCoords_smooth D s i
  projects := by
    filter_upwards [sectionCoords_germ D s i,frame_near D s i] with z hz he
    exact (congrArg D.proj hz).trans (i.over _ he.1)

omit [IsScalarTower ℝ ℂ S.model] in
theorem decode_deriv :
    HasMFDerivAt B B (decode S s) 0 (ContinuousLinearMap.id ℝ S.model) := by
  let e := chartAt S.model s
  refine ⟨(decode_hol S (zero_mem_centeredTarget S s)).continuousAt,?_⟩
  have hd : HasFDerivAt (fun z => chartAt S.model (decode S s 0) (decode S s z))
      (ContinuousLinearMap.id ℝ S.model) 0 := by
    rw [decode_zero]
    refine ((hasFDerivAt_id (0 : S.model)).add_const (e s)).congr_of_eventuallyEq ?_
    filter_upwards [(centeredTarget_open S s).eventually_mem (zero_mem_centeredTarget S s)]
      with z hz
    exact e.right_inv hz
  exact hd.hasFDerivWithinAt

theorem frameGauge_potential : potential D Ω (frameGauge D s i) 0 = sectionForm D Ω s i := by
  let _ := D.smoothTotal
  let e := chartAt E (i.sec s)
  let w := sectionCoords D s i
  have hs : HasMFDerivAt B J i.sec (decode S s 0) (mfderiv B J i.sec s) := by
    rw [decode_zero]
    exact (i.smooth_sec.contMDiffAt (i.open_dom.mem_nhds i.mem)).mdifferentiableAt
      (by simp) |>.hasMFDerivAt
  have h₁ := (hs.comp 0 (decode_deriv s)).congr_of_eventuallyEq (sectionCoords_germ D s i)
  have ht : MDifferentiableAt J J e.symm (w 0) :=
    (mdifferentiable_chart (I := J) (i.sec s)).symm.mdifferentiableAt
      (frameGauge D s i).target_mem
  have hw : DifferentiableAt ℝ w 0 := (sectionCoords_smooth D s i).self_of_nhds.differentiableAt
    (by simp)
  have h₂ := ht.hasMFDerivAt.comp 0 hw.hasFDerivAt.hasMFDerivAt
  have he : e.symm (w 0) = i.sec s := (sectionCoords_germ D s i).self_of_nhds.trans
    (congrArg i.sec (decode_zero S s))
  apply ContinuousLinearMap.ext
  intro v
  have hv := DFunLike.congr_fun (h₂.mfderiv.symm.trans h₁.mfderiv) v
  change (Ω.omega (e.symm (w 0)) : E →L[ℝ] G.model)
    ((mfderiv J J e.symm (w 0) : E →L[ℝ] E) (fderiv ℝ w 0 v)) = _
  rw [he]
  exact congrArg (Ω.omega (i.sec s)) hv

theorem frameGauge_component (p : Bool) (v : S.model) :
    component (potential D Ω (frameGauge D s i)) p v 0 = formCoefficient D Ω s i p v := by
  unfold component
  rw [frameGauge_potential]
  rfl

end NonlinearBKNMorphism.ClassicalBundles.Principal
