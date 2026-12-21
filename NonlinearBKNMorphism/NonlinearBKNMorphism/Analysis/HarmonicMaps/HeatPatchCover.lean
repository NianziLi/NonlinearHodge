import NonlinearBKNMorphism.Analysis.HarmonicMaps.LiftedSourceMetric
import Mathlib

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

/-- A lifted coordinate ball with a fixed target chart. The ball has
four nested radii, used respectively for the partition, the outer
cutoff, the region of exact extension and the full smooth chart. -/
structure HeatPatch (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E S] [ChartedSpace E D]
    [ChartedSpace F Y] (π : D → S) (f : D → Y) where
  p : D
  y : Y
  r : ℝ
  hr : 0 < r
  centerEq : chartAt E p p = chartAt E (π p) (π p)
  inside : closedBall (chartAt E p p) (4*r) ⊆ (chartAt E p).target
  projects : ∀ z ∈ closedBall (chartAt E p p) (4*r),
    z ∈ (chartAt E (π p)).target ∧ π ((chartAt E p).symm z) = (chartAt E (π p)).symm z
  target : ∀ z ∈ closedBall (chartAt E p p) (4*r),
    f ((chartAt E p).symm z) ∈ (chartAt F y).source

namespace HeatPatch
variable (P : HeatPatch E F π f)

def center : E := chartAt E P.p P.p
def base := chartAt E (π P.p)
def lift (z : E) : D := (chartAt E P.p).symm z
def region (s : ℝ) : Set S := P.base.source ∩ P.base ⁻¹' ball P.center s

lemma regionOpen (s : ℝ) : IsOpen (P.region s) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact inter_mem (P.base.open_source.mem_nhds hx.1)
    (P.base.continuousAt hx.1 (isOpen_ball.mem_nhds hx.2))

lemma regionMono {a b : ℝ} (hab : a ≤ b) : P.region a ⊆ P.region b :=
  fun _ hx => ⟨hx.1,ball_subset_ball hab hx.2⟩

lemma center_mem : π P.p ∈ P.region P.r := by
  refine ⟨mem_chart_source _ _,?_⟩
  change chartAt E (π P.p) (π P.p) ∈ ball (chartAt E P.p P.p) P.r
  rw [P.centerEq]
  exact mem_ball_self P.hr

lemma sheet {s : S} (hs : s ∈ P.region (4*P.r)) :
    π (P.lift (P.base s)) = s :=
  (P.projects _ (ball_subset_closedBall hs.2)).2.trans (P.base.left_inv hs.1)

lemma base_mem {s : ℝ} (hs : s ≤ 4*P.r) {x : E} (hx : x ∈ ball P.center s) :
    P.base.symm x ∈ P.region s := by
  have ht : x ∈ P.base.target := (P.projects x (ball_subset_closedBall (ball_subset_ball hs hx))).1
  refine ⟨P.base.map_target ht,?_⟩
  change P.base (P.base.symm x) ∈ ball P.center s
  rwa [P.base.right_inv ht]

lemma region_cover {s : S} (hs : s ∈ P.region (4*P.r)) :
    P.base s ∈ (chartAt E P.p).target ∧ f (P.lift (P.base s)) ∈ (chartAt F P.y).source :=
  ⟨P.inside (ball_subset_closedBall hs.2),P.target _ (ball_subset_closedBall hs.2)⟩

end HeatPatch

def SheetCharts (E : Type*) [NormedAddCommGroup E] [ChartedSpace E S] [ChartedSpace E D]
    (π : D → S) : Prop :=
  (∀ d y : D, chartAt E d y = chartAt E (π d) (π y)) ∧
  ∀ d y : D, y ∈ (chartAt E d).source → π y ∈ (chartAt E (π d)).source

universe u

theorem liftedSheetCharts {M : ComplexManifold.{u}} {D : Type u} [TopologicalSpace D]
    {π : D → M.carrier} (hp : IsCoveringMap π) :
    letI := liftedChartedSpace (S := M) hp.isLocalHomeomorph
    SheetCharts M.model π :=
  ⟨LiftedSource.chart_eq (S := M) hp, fun _ _ => LiftedSource.in_source (S := M) hp⟩

theorem heatPatchAt (hπ : SheetCharts E π) (hf : Continuous f) (p : D) :
    ∃ P : HeatPatch E F π f, P.p = p := by
  let a := chartAt E p
  let b := chartAt E (π p)
  let c := chartAt F (f p)
  have hx : p ∈ a.source := mem_chart_source E _
  have hp : a p ∈ a.target := a.map_source hx
  have hy : f (a.symm (a p)) ∈ c.source := by rw [a.left_inv hx]; exact mem_chart_source F _
  have hv := ((hf.continuousAt.comp (a.symm.continuousAt hp)) (c.open_source.mem_nhds hy))
  obtain ⟨R,hR,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (a.open_target.mem_nhds hp) hv)
  have hb : closedBall (a p) (4*(R/8)) ⊆ ball (a p) R :=
    closedBall_subset_ball (by linarith)
  refine ⟨⟨p,f p,R/8,by positivity,hπ.1 p p,fun _ hz => (hs (hb hz)).1,?_,
    fun _ hz => (hs (hb hz)).2⟩,rfl⟩
  intro z hz
  have ht := a.map_target (hs (hb hz)).1
  have hu : π (a.symm z) ∈ b.source := hπ.2 _ _ ht
  have he : b (π (a.symm z)) = z :=
    (hπ.1 p _).symm.trans (a.right_inv (hs (hb hz)).1)
  change z ∈ b.target ∧ π (a.symm z) = b.symm z
  exact ⟨he ▸ b.map_source hu,(b.left_inv hu).symm.trans (congrArg b.symm he)⟩

/-- A finite cover of the compact base with a smooth subordinate
partition and a cutoff identically one near each partition support. -/
structure HeatCover (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E S] [ChartedSpace E D]
    [ChartedSpace F Y] (π : D → S) (f : D → Y) where
  count : ℕ
  patch : Fin count → HeatPatch E F π f
  χ : Fin count → S → ℝ
  ψ : Fin count → S → ℝ
  smoothχ : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (χ i)
  smoothψ : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (ψ i)
  boundχ : ∀ i x, χ i x ∈ Icc 0 1
  boundψ : ∀ i x, ψ i x ∈ Icc 0 1
  sum : ∀ x, ∑ i, χ i x = 1
  inner : ∀ i, tsupport (χ i) ⊆ (patch i).region (patch i).r
  outer : ∀ i, tsupport (ψ i) ⊆ (patch i).region (2*(patch i).r)
  one : ∀ i, ∀ x ∈ tsupport (χ i), ∀ᶠ y in 𝓝 x, ψ i y = 1

variable [FiniteDimensional ℝ E] [CompactSpace S] [T2Space S] [IsManifold 𝓘(ℝ,E) ∞ S]

theorem heatCoverExists (hπ : SheetCharts E π) (hs : Function.Surjective π)
    (hf : Continuous f) : Nonempty (HeatCover E F π f) := by
  classical
  have hc (s : S) : ∃ P : HeatPatch E F π f, s ∈ P.region P.r := by
    obtain ⟨d,rfl⟩ := hs s
    obtain ⟨P,rfl⟩ := heatPatchAt (F := F) hπ hf d
    exact ⟨P,P.center_mem⟩
  choose B hB using hc
  let V := fun s => (B s).region (B s).r
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover V
    (fun _ => HeatPatch.regionOpen _ _) (fun s _ => mem_iUnion.mpr ⟨s,hB s⟩)
  let m := Fintype.card I
  let e : I ≃ Fin m := Fintype.equivFin _
  let P := fun i => B (e.symm i).val
  let U := fun i => (P i).region (P i).r
  have hu : univ ⊆ ⋃ i, U i := by
    intro s h
    obtain ⟨x,hx,hv⟩ := mem_iUnion₂.mp (hI h)
    exact mem_iUnion.mpr ⟨e ⟨x,hx⟩,by simp only [U,P,Equiv.symm_apply_apply];exact hv⟩
  obtain ⟨χ,hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E)
    isClosed_univ U (fun i => (P i).regionOpen _) hu
  let W := fun i => (P i).region (2*(P i).r)
  have dis (i) : Disjoint (W i)ᶜ (tsupport (χ i)) := by
    refine disjoint_left.mpr fun s hs' h => hs' ?_
    exact (P i).regionMono (by linarith [(P i).hr]) (hχ i h)
  choose ψ h0 h1 hb using fun i => exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,E)
    (n := ⊤) ((P i).regionOpen _).isClosed_compl (isClosed_tsupport _) (dis i)
  refine ⟨⟨m,P,fun i => χ i,fun i => ψ i,fun i => (χ i).contMDiff,
    fun i => (ψ i).contMDiff,fun i x => ⟨χ.nonneg i x,χ.le_one i x⟩,hb,?_,hχ,?_,?_⟩⟩
  · intro x
    simpa only [finsum_eq_sum_of_fintype] using χ.sum_eq_one (mem_univ x)
  · intro i x hx
    by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr ((h0 i).filter_mono
      (nhds_le_nhdsSet (show x ∈ (W i)ᶜ from hn)))) hx
  · intro i x hx
    exact (h1 i).filter_mono (nhds_le_nhdsSet hx)

section Localize
namespace HeatPatch
variable (P : HeatPatch E F π f)

/-- Extension by zero of a base function in the chosen coordinate
chart. Compact chart support prevents a jump across the boundary. -/
def localize (u : S → ℝ) : E → ℝ := P.base.target.indicator (u ∘ P.base.symm)

omit [CompactSpace S] [T2Space S] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ S] in
theorem localize_apply (u : S → ℝ) {x : E} (hx : x ∈ P.base.target) :
    P.localize u x = u (P.base.symm x) := indicator_of_mem hx _

omit [CompactSpace S] [T2Space S] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ S] in
theorem localize_support {u : S → ℝ} {r : ℝ} (hs : tsupport u ⊆ P.region r) :
    tsupport (P.localize u) ⊆ closedBall P.center r := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have he : x ∈ P.base.target := by
    by_contra hn
    exact hx (indicator_of_notMem hn _)
  have hu : P.base.symm x ∈ Function.support u :=
    fun hu => hx ((P.localize_apply u he).trans hu)
  have hm := (hs (subset_tsupport u hu)).2
  change P.base (P.base.symm x) ∈ ball P.center r at hm
  rw [P.base.right_inv he] at hm
  exact ball_subset_closedBall hm

omit [CompactSpace S] [T2Space S] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ S] in
theorem localize_germ {u : S → ℝ} {x : E} (hx : x ∈ P.base.target) :
    P.localize u =ᶠ[𝓝 x] u ∘ P.base.symm :=
  (P.base.open_target.eventually_mem hx).mono fun _ hy => P.localize_apply u hy

omit [CompactSpace S] [T2Space S] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ S] in
theorem localize_to_base {u : S → ℝ} {x : E} (hx : x ∈ P.base.target)
    (h : x ∈ tsupport (P.localize u)) : P.base.symm x ∈ tsupport u := by
  by_contra hn
  have hv := (P.base.symm.continuousAt hx).tendsto.eventually
    (notMem_tsupport_iff_eventuallyEq.mp hn)
  exact (notMem_tsupport_iff_eventuallyEq.mpr ((P.localize_germ hx).trans hv)) h

omit [CompactSpace S] [T2Space S] [FiniteDimensional ℝ E] in
theorem localize_smooth {u : S → ℝ} {r : ℝ} (hr : r ≤ 4*P.r)
    (hs : tsupport u ⊆ P.region r) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u) :
    ContDiff ℝ ∞ (P.localize u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hm : x ∈ tsupport (P.localize u)
  · have he : x ∈ P.base.target :=
      (P.projects x (closedBall_subset_closedBall hr (P.localize_support hs hm))).1
    have hb : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.base.symm x :=
      contMDiffOn_chart_symm.contMDiffAt (P.base.open_target.mem_nhds he)
    exact (contMDiffAt_iff_contDiffAt.mp ((hu _).comp x hb)).congr_of_eventuallyEq
      (P.localize_germ he)
  exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp hm)

end HeatPatch

namespace HeatCover
variable (C : HeatCover E F π f)

def innerCut (i : Fin C.count) := (C.patch i).localize (C.χ i)
def outerCut (i : Fin C.count) := (C.patch i).localize (C.ψ i)

omit [CompactSpace S] [T2Space S] in
theorem cutoffs (i : Fin C.count) :
    ContDiff ℝ ∞ (C.innerCut i) ∧ ContDiff ℝ ∞ (C.outerCut i) ∧
    HasCompactSupport (C.innerCut i) ∧ HasCompactSupport (C.outerCut i) ∧
    tsupport (C.innerCut i) ⊆ closedBall (C.patch i).center (C.patch i).r ∧
    tsupport (C.outerCut i) ⊆ closedBall (C.patch i).center (2*(C.patch i).r) ∧
    ∀ x ∈ tsupport (C.innerCut i), ∀ᶠ y in 𝓝 x, C.outerCut i y = 1 := by
  let P := C.patch i
  have hl : P.r ≤ 4*P.r := by linarith [P.hr]
  have ha : 2*P.r ≤ 4*P.r := by linarith [P.hr]
  have hi := P.localize_support (C.inner i)
  have ho := P.localize_support (C.outer i)
  refine ⟨P.localize_smooth hl (C.inner i) (C.smoothχ i),
    P.localize_smooth ha (C.outer i) (C.smoothψ i),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hi,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) ho,hi,ho,?_⟩
  intro x hx
  have he : x ∈ P.base.target := (P.projects x (closedBall_subset_closedBall hl (hi hx))).1
  have hy := C.one i _ (P.localize_to_base he hx)
  filter_upwards [P.base.open_target.mem_nhds he,
    (P.base.symm.continuousAt he).tendsto.eventually hy] with z hz hh
  exact (P.localize_apply _ hz).trans hh

end HeatCover
end Localize

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
