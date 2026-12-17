import ComplexFiberBundle.Geometry.HodgeVariation.GlueDiskTrial
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
set_option maxHeartbeats 2400000


namespace DiskFamily
open TrimmedAtlas

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [TopologicalSpace Z] {ι : Type}
  {D : CurveDisks X ι} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  (L : DiskFamily D A Y) (N : DiskFamily D B Z)
  {x : X} {i j : ι}

theorem projection_zero (x : X) : L.p (L.m x) = 0 := by
  obtain ⟨i,hi⟩ := D.cover x
  have h := inner_large (inner_up hi)
  rw [← L.fst i _ (L.mem i x h),L.center i x h]

theorem center_continuous : Continuous L.m := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨i,hi⟩ := D.cover x
  have h := inner_large (inner_up hi)
  have ht := (L.E i).map_source (L.mem i x h)
  rw [L.center i x h] at ht
  have he : ContinuousAt (fun y => ((0:A),D.e i y)) x :=
    continuousAt_const.prodMk ((D.e i).continuousAt hi.1)
  apply (((L.E i).continuousAt_symm ht).comp (f := fun y => ((0:A),D.e i y)) he).congr_of_eventuallyEq
  filter_upwards [((D.d i).open_inner _).mem_nhds h] with y hy
  exact ((congrArg (L.E i).symm (L.center i y hy).symm).trans
    ((L.E i).left_inv (L.mem i y hy))).symm

def graph (H : Y → Z) (y : Y) := (L.p y,H y)

def readTarget (N : DiskFamily D B Z) (i : ι) (q : A × Z) :=
  (q.1,(N.E i q.2).2)

structure Represents (s : A → Unknown ι B) (H : Y → Z) : Prop where
  center : ∀ x, H (L.m x) = N.m x
  coords : ∀ x i, x ∈ (D.d i).inner (1/4) → ∀ᶠ y in 𝓝 (L.m x),
    H y ∈ (N.E i).source ∧ N.E i (H y) = L.value s i y ∧ N.p (H y) = (s (L.p y)).2

variable {L N} {H : Y → Z} {s : A → Unknown ι B}

namespace Represents
variable (h : L.Represents N s H)

include h
theorem in_chart (hi : x ∈ (D.d i).inner (1/4)) :
    ∀ᶠ y in 𝓝 (L.m x), N.readTarget i (L.graph H y) = liftChart s i (L.E i y) := by
  filter_upwards [h.coords x i hi,(L.E i).open_source.mem_nhds
    (L.mem i x (inner_large (inner_up hi)))] with y hy hs
  change (L.p y,(N.E i (H y)).2) =
    ((L.E i y).1,TrimmedAtlas.corrected (s (L.E i y).1) i (L.E i y).2)
  rw [hy.2.1,L.fst i y hs]
  rfl

variable [Fintype ι] [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]

theorem local_cont (ha : AnalyticAt ℂ s 0) (x : X) :
    ∀ᶠ y in 𝓝 (L.m x), ContinuousAt H y ∧ N.p (H y) = (s (L.p y)).2 := by
  obtain ⟨i,hi⟩ := D.cover x
  have h' := inner_large (inner_up hi)
  have hm := L.mem i x h'
  have ht := ((L.E i).continuousAt hm).tendsto
  rw [L.center i x h'] at ht
  have hz : ‖D.e i x‖ < 1 := mem_ball_zero_iff.mp
    (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1) hi.2)
  have he := (h.coords x i hi).and (h.in_chart hi)
  filter_upwards [he.eventually_nhds,(L.E i).open_source.mem_nhds hm,
    ht.eventually (liftChart_analytic ha i hz).eventually_analyticAt,
    (L.projected h').eventually ha.eventually_analyticAt] with y hy hys he' ha'
  have hs := hy.self_of_nhds.1
  refine ⟨?_,hs.2.2⟩
  have hp : ContinuousAt L.p y := by
    apply ((L.E i).continuousAt hys).fst.congr_of_eventuallyEq
    filter_upwards [(L.E i).open_source.mem_nhds hys] with t h
    exact (L.fst i t h).symm
  have hd : ContinuousAt (N.E i ∘ H) y := by
    have ha'' : ContinuousAt (fun t => (s (L.p t)).2) y :=
      (ha'.continuousAt.comp (f := L.p) hp).snd
    have hh := he'.continuousAt.comp (f := L.E i) ((L.E i).continuousAt hys)
    apply (ha''.prodMk hh.snd).congr_of_eventuallyEq
    filter_upwards [hy] with t h
    have h1 := congrArg Prod.fst h.1.2.1
    have h2 := congrArg Prod.snd h.2
    exact Prod.ext h1 h2
  apply (((N.E i).continuousAt_symm ((N.E i).map_source hs.1)).comp
    (f := N.E i ∘ H) hd).congr_of_eventuallyEq
  filter_upwards [hy] with t h
  exact ((N.E i).left_inv h.1.1).symm

theorem uniform_injection [CompactSpace X] [T2Space Z] (ha : AnalyticAt ℂ s 0)
    (hs : s 0 = 0) (hn : Function.Injective N.m) :
    ∃ U, IsOpen U ∧ Set.range L.m ⊆ U ∧ InjOn (L.graph H) U := by
  have hc : InjOn (L.graph H) (Set.range L.m) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ he
    have hh : H (L.m a) = H (L.m b) := congrArg Prod.snd he
    rw [h.center,h.center] at hh
    exact congrArg L.m (hn hh)
  apply hc.exists_isOpen_superset (isCompact_range L.center_continuous)
  · rintro _ ⟨x,rfl⟩
    obtain ⟨i,hi⟩ := D.cover x
    have hp := L.projected (inner_large (inner_up hi))
    rw [← L.projection_zero x] at hp
    exact ContinuousAt.prodMk (show ContinuousAt L.p (L.m x) from hp)
      (h.local_cont ha x).self_of_nhds.1
  · rintro _ ⟨x,rfl⟩
    obtain ⟨i,hi⟩ := D.cover x
    have h' := inner_large (inner_up hi)
    have hm := L.mem i x h'
    obtain ⟨V,hV,hv,e,hsrc,hf,_⟩ := liftChart_embedding hs ha i
    have ht : L.E i (L.m x) ∈ e.source := by
      rw [hsrc,L.center i x h']
      exact ⟨hv,(inner_up hi).2⟩
    let U := {y | (N.readTarget i (L.graph H y) = liftChart s i (L.E i y)) ∧
      y ∈ (L.E i).source ∧ L.E i y ∈ e.source}
    have hu : U ∈ 𝓝 (L.m x) := inter_mem (h.in_chart hi)
      (inter_mem ((L.E i).open_source.mem_nhds hm)
        (((L.E i).continuousAt hm).preimage_mem_nhds (e.open_source.mem_nhds ht)))
    refine ⟨U,hu,fun y hy z hz he => ?_⟩
    apply (L.E i).injOn hy.2.1 hz.2.1
    apply e.injOn hy.2.2 hz.2.2
    rw [hf,← hy.1,← hz.1,he]

end Represents
end DiskFamily

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
