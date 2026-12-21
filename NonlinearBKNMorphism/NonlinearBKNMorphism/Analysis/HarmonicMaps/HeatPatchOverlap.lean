import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatPatchCover
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold RealInnerProductSpace
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


variable {S D Y : Type*} [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace Y]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E S] [ChartedSpace E D]
  [ChartedSpace F Y] {π : D → S} {f : D → Y}


namespace HeatPatch
variable (P Q : HeatPatch E F π f)

/-- Coordinate change on the base from P to Q. -/
def shift (x : E) : E := Q.base (P.base.symm x)

/-- Open set on which both lifted coordinate systems and both
trivializations are valid. -/
def overlapSet : Set E :=
  ball P.center (4*P.r) ∩ P.base.symm ⁻¹' Q.region (4*Q.r)

lemma open_overlapSet : IsOpen (P.overlapSet Q) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have ht := (P.projects x (ball_subset_closedBall hx.1)).1
  exact inter_mem (isOpen_ball.mem_nhds hx.1)
    (P.base.symm.continuousAt ht ((Q.regionOpen _).mem_nhds hx.2))

lemma overlap_mem {s : S} (hs : s ∈ P.region (4*P.r)) (ht : s ∈ Q.region (4*Q.r)) :
    P.base s ∈ P.overlapSet Q :=
  ⟨hs.2,show P.base.symm (P.base s) ∈ Q.region (4*Q.r) by rwa [P.base.left_inv hs.1]⟩

lemma shift_mem {x : E} (hx : x ∈ P.overlapSet Q) : P.shift Q x ∈ Q.overlapSet P := by
  have h := Q.overlap_mem P hx.2 (P.base_mem le_rfl hx.1)
  exact h

lemma shift_left {x : E} (hx : x ∈ P.overlapSet Q) : Q.shift P (P.shift Q x) = x := by
  have h : P.base.symm x ∈ Q.region (4*Q.r) := hx.2
  unfold shift
  rw [Q.base.left_inv h.1,P.base.right_inv (P.projects _ (ball_subset_closedBall hx.1)).1]

lemma shift_smooth [IsManifold 𝓘(ℝ,E) ∞ S] {x : E} (hx : x ∈ P.overlapSet Q) :
    ContDiffAt ℝ ∞ (P.shift Q) x := by
  have ht := (P.projects x (ball_subset_closedBall hx.1)).1
  have h₁ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.base.symm x :=
    contMDiffOn_chart_symm.contMDiffAt (P.base.open_target.mem_nhds ht)
  have h₂ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ Q.base (P.base.symm x) :=
    contMDiffOn_chart.contMDiffAt (Q.base.open_source.mem_nhds hx.2.1)
  exact contMDiffAt_iff_contDiffAt.mp (h₂.comp x h₁)

lemma section_continuous {s : S} (hs : s ∈ P.region (4*P.r)) :
    ContinuousAt (fun t => P.lift (P.base t)) s :=
  ((chartAt E P.p).symm.continuousAt (P.region_cover hs).1).comp (P.base.continuousAt hs.1)

variable {Γ : Type*} [Group Γ] [MulAction Γ D] [ContinuousConstSMul Γ D]

/-- A single deck transformation compares the two lifts near any
overlap point. The overlap need not be connected. -/
theorem overlap (hp : IsLocalHomeomorph π)
    (hd : ∀ γ : Γ, ∀ d : D, π (γ • d) = π d)
    (ht : ∀ a b : D, π b = π a → ∃! γ : Γ, γ • a = b)
    {s : S} (hs : s ∈ P.region (4*P.r)) (hu : s ∈ Q.region (4*Q.r)) :
    ∃! γ : Γ, ∀ᶠ t in 𝓝 s, Q.lift (Q.base t) = γ • P.lift (P.base t) := by
  obtain ⟨γ,hγ,huniq⟩ := ht _ _ ((Q.sheet hu).trans (P.sheet hs).symm)
  refine ⟨γ,?_,fun δ hδ => huniq δ hδ.self_of_nhds.symm⟩
  obtain ⟨e,he,hπ⟩ := hp (Q.lift (Q.base s))
  have hf : ContinuousAt (fun t => γ • P.lift (P.base t)) s :=
    (continuous_const_smul γ).continuousAt.comp (P.section_continuous hs)
  have hg : γ • P.lift (P.base s) ∈ e.source := hγ.symm ▸ he
  filter_upwards [(P.regionOpen _).mem_nhds hs,(Q.regionOpen _).mem_nhds hu,
    (Q.section_continuous hu) (e.open_source.mem_nhds he),hf (e.open_source.mem_nhds hg)]
    with t h₁ h₂ h₃ h₄
  apply e.injOn h₃ h₄
  rw [← hπ,hd,P.sheet h₁,Q.sheet h₂]

theorem overlap_local (hp : IsLocalHomeomorph π)
    (hd : ∀ γ : Γ, ∀ d : D, π (γ • d) = π d)
    (ht : ∀ a b : D, π b = π a → ∃! γ : Γ, γ • a = b)
    {x : E} (hx : x ∈ P.overlapSet Q) :
    ∃! γ : Γ, ∀ᶠ z in 𝓝 x, Q.lift (P.shift Q z) = γ • P.lift z := by
  have hb := P.base_mem le_rfl hx.1
  have hq : P.base.symm x ∈ Q.region (4*Q.r) := hx.2
  have he := (P.projects x (ball_subset_closedBall hx.1)).1
  obtain ⟨γ,hγ,-⟩ := P.overlap Q hp hd ht hb hq
  have hnear : ∀ᶠ z in 𝓝 x, Q.lift (P.shift Q z) = γ • P.lift z := by
    filter_upwards [P.base.open_target.mem_nhds he,
      (P.base.symm.continuousAt he).tendsto.eventually hγ] with z hz h
    rwa [P.base.right_inv hz] at h
  refine ⟨γ,hnear,?_⟩
  intro δ hδ
  have ho := (Q.sheet hq).trans (P.projects x (ball_subset_closedBall hx.1)).2.symm
  exact (ht _ _ ho).unique hδ.self_of_nhds.symm hnear.self_of_nhds.symm

end HeatPatch

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
