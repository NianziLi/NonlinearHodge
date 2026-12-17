import ComplexFiberBundle.Geometry.HodgeVariation.DiskFamily
import ComplexFiberBundle.Geometry.HodgeVariation.NonlinearDiskMatching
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

/-- Use the quarter disks as a choice of sources for the local maps. -/
def eligible (i : ι) (y : Y) : Prop :=
  y ∈ (L.E i).source ∧ (L.E i y).2 ∈ ball (0:ℂ) (1/4)

theorem inner_up (hi : x ∈ (D.d i).inner (1/4)) : x ∈ (D.d i).inner (1/2) :=
  ⟨hi.1,ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1/2) (show D.e i x ∈ ball 0 _ from hi.2)⟩

theorem inner_large (hi : x ∈ (D.d i).inner (1/2)) : x ∈ (D.d i).inner 2 :=
  ⟨hi.1,ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 2) (show D.e i x ∈ ball 0 _ from hi.2)⟩

theorem projected (hi : x ∈ (D.d i).inner 2) : Tendsto L.p (𝓝 (L.m x)) (𝓝 0) := by
  have hm := L.mem i x hi
  have h := ((L.E i).continuousAt hm).fst.tendsto
  rw [L.center i x hi] at h
  apply h.congr'
  filter_upwards [(L.E i).open_source.mem_nhds hm] with y hy
  exact L.fst i y hy

theorem chosen (hi : x ∈ (D.d i).inner (1/4)) :
    ∀ᶠ y in 𝓝 (L.m x), L.eligible i y := by
  have hm := L.mem i x (inner_large (inner_up hi))
  have hn := ((L.E i).continuousAt hm).snd.tendsto
  rw [L.center i x (inner_large (inner_up hi))] at hn
  filter_upwards [(L.E i).open_source.mem_nhds hm,
    hn.eventually (isOpen_ball.mem_nhds (show D.e i x ∈ ball 0 (1/4) from hi.2))] with y hy he
  exact ⟨hy,he⟩

/-- A small source disk cannot approach a central point outside the
corresponding larger disk.  This uses the chart inverse on a compact set. -/
theorem refine_eligible [T2Space Y] (hm : Function.Injective L.m) (x : X) (j : ι) :
    ∀ᶠ y in 𝓝 (L.m x), L.eligible j y → x ∈ (D.d j).inner (1/2) := by
  by_cases hx : x ∈ (D.d j).inner (1/2)
  · exact Eventually.of_forall (fun _ _ => hx)
  have hk := isCompact_closedBall (0:ℂ) (1/4)
  have he : ∀ᶠ a in 𝓝 ((0:A),L.m x), ∀ z ∈ closedBall (0:ℂ) (1/4),
      (L.E j).symm (a.1,z) ≠ a.2 := by
    apply hk.eventually_forall_of_forall_eventually
    intro z hz
    have hz' : z ∈ (D.e j).target :=
      (D.d j).large (closedBall_subset_closedBall (by norm_num : (1:ℝ)/4 ≤ 2) hz)
    let x' := (D.e j).symm z
    have hi : x' ∈ (D.d j).inner (1/2) := by
      refine ⟨(D.e j).map_target hz',?_⟩
      change D.e j ((D.e j).symm z) ∈ ball 0 (1/2)
      rw [(D.e j).right_inv hz']
      exact closedBall_subset_ball (by norm_num : (1:ℝ)/4 < 1/2) hz
    have hc := L.center j x' (inner_large hi)
    rw [show D.e j x' = z from (D.e j).right_inv hz'] at hc
    have hs := L.mem j x' (inner_large hi)
    have ht : ((0:A),z) ∈ (L.E j).target := hc ▸ (L.E j).map_source hs
    have hn : (L.E j).symm (0,z) ≠ L.m x := by
      rw [← hc,(L.E j).left_inv hs]
      exact fun e => hx ((hm e) ▸ hi)
    have hv : ContinuousAt (fun q : (A × Y) × ℂ => (L.E j).symm (q.1.1,q.2))
        ((0,L.m x),z) := ((L.E j).continuousAt_symm ht).comp
      (f := fun q : (A × Y) × ℂ => (q.1.1,q.2))
      ((continuousAt_fst.comp continuousAt_fst).prodMk continuousAt_snd)
    have hy : ContinuousAt (fun q : (A × Y) × ℂ => q.1.2) ((0,L.m x),z) :=
      continuousAt_snd.comp continuousAt_fst
    exact (hv.prodMk hy).preimage_mem_nhds
      (isClosed_diagonal.isOpen_compl.mem_nhds hn)
  obtain ⟨i,hi⟩ := D.cover x
  have hq := (L.projected (inner_large (inner_up hi))).prodMk_nhds tendsto_id
  filter_upwards [hq.eventually he] with y hy h
  have hn : (L.E j).symm (L.p y,(L.E j y).2) ≠ y :=
    hy (L.E j y).2 (ball_subset_closedBall h.2)
  rw [← L.fst j y h.1,Prod.mk.eta,(L.E j).left_inv h.1] at hn
  exact False.elim (hn rfl)

variable [Fintype ι] [CompleteSpace B] {s : A → Unknown ι B}

def value (s : A → Unknown ι B) (i : ι) (y : Y) :=
  ((s (L.p y)).2,TrimmedAtlas.corrected (s (L.p y)) i (L.E i y).2)

def localMap (s : A → Unknown ι B) (i : ι) (y : Y) :=
  (N.E i).symm (L.value s i y)

omit [NormedSpace ℂ B] [Fintype ι] [CompleteSpace B] in
theorem central_value (hs : s 0 = 0) (hi : x ∈ (D.d i).inner 2) :
    L.value s i (L.m x) = (0,D.e i x) := by
  unfold value
  rw [← L.fst i _ (L.mem i x hi),L.center i x hi]
  simp [hs,center_corr]

omit [Fintype ι] [CompleteSpace B] in
theorem local_center (hs : s 0 = 0) (hi : x ∈ (D.d i).inner 2) :
    L.localMap N s i (L.m x) = N.m x := by
  rw [localMap,L.central_value hs hi,← N.center i x hi,(N.E i).left_inv (N.mem i x hi)]

theorem value_tends (hs : s 0 = 0) (ha : AnalyticAt ℂ s 0) (hi : x ∈ (D.d i).inner (1/2)) :
    Tendsto (L.value s i) (𝓝 (L.m x)) (𝓝 (0,D.e i x)) := by
  have h := ((L.E i).continuousAt (L.mem i x (inner_large hi))).snd.tendsto
  rw [L.center i x (inner_large hi)] at h
  have hz : ‖D.e i x‖ < 1 := mem_ball_zero_iff.mp (ball_subset_ball (by norm_num :
    (1:ℝ)/2 ≤ 1) hi.2)
  have hm := L.projected (inner_large hi)
  have hc : ContinuousAt s 0 := ha.continuousAt
  have hv : ContinuousAt (fun q : A × ℂ => ((s q.1).2,TrimmedAtlas.corrected (s q.1) i q.2)) (0,D.e i x) :=
    (hc.snd.comp (g := fun t => (s t).2) (f := Prod.fst) (continuousAt_fst (p := ((0:A),D.e i x)))).prodMk (liftChart_analytic ha i hz).continuousAt.snd
  have hv' := hv.tendsto
  simp only [hs,center_corr,Prod.snd_zero] at hv'
  exact hv'.comp (hm.prodMk_nhds h)

theorem local_valid (hs : s 0 = 0) (ha : AnalyticAt ℂ s 0)
    (hi : x ∈ (D.d i).inner (1/2)) (hj : x ∈ (D.d j).inner (1/2)) :
    ∀ᶠ y in 𝓝 (L.m x), L.value s i y ∈ (N.E i).target ∧ L.localMap N s i y ∈ (N.E j).source := by
  have ht := L.value_tends hs ha hi
  rw [← N.center i x (inner_large hi)] at ht
  have hm := N.mem i x (inner_large hi)
  have htg := (N.E i).map_source hm
  have hc := ((N.E i).continuousAt_symm htg).tendsto.comp ht
  rw [(N.E i).left_inv hm] at hc
  filter_upwards [ht.eventually ((N.E i).open_target.mem_nhds htg),
    hc.eventually ((N.E j).open_source.mem_nhds (N.mem j x (inner_large hj)))] with y h1 h2
  exact ⟨h1,h2⟩

omit [Fintype ι] in
theorem overlap_near (hi : x ∈ (D.d i).inner (1/2)) (hj : x ∈ (D.d j).inner (1/2)) :
    ∀ᶠ y in 𝓝 (L.m x), (L.E i y).2 ∈ D.overlap i j := by
  have h := ((L.E i).continuousAt (L.mem i x (inner_large hi))).snd.tendsto
  rw [L.center i x (inner_large hi)] at h
  have ht : Tendsto (fun y => (L.E i y).2) (𝓝 (L.m x)) (𝓝 (D.e i x)) := h
  have hu := ((D.e i).continuousAt_symm ((D.e i).map_source hi.1)).tendsto.comp ht
  rw [(D.e i).left_inv hi.1] at hu
  have hj' : x ∈ (D.d j).inner (3/4) :=
    ⟨hj.1,ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 3/4) (show D.e j x ∈ ball 0 _ from hj.2)⟩
  have hz : D.e i x ∈ ball (0:ℂ) 1 := ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) hi.2
  filter_upwards [ht.eventually (isOpen_ball.mem_nhds hz),
    hu.eventually (((D.d j).open_inner _).mem_nhds hj')] with y hy h'
  exact ⟨ball_subset_closedBall hy,h'.1,ball_subset_closedBall h'.2⟩

variable [T2Space X]
  (hs : s 0 = 0) (ha : AnalyticAt ℂ s 0)
  (hmatch : ∀ᶠ t in 𝓝 0, D.tangentAtlas.Matches L.trans (fun i j => N.trans j i) t (s t))
include hs ha hmatch

theorem agree (hi : x ∈ (D.d i).inner (1/2)) (hj : x ∈ (D.d j).inner (1/2)) :
    L.localMap N s i =ᶠ[𝓝 (L.m x)] L.localMap N s j := by
  filter_upwards [L.local_valid N hs ha hi hi,L.local_valid N hs ha hj hi,
    L.overlap_near hi hj,(L.projected (inner_large hi)).eventually hmatch,
    (L.E i).open_source.mem_nhds (L.mem i x (inner_large hi))] with y h1 h2 hz h hsrc
  have he := h i j _ hz
  have ht : L.trans i j (L.p y,(L.E i y).2) = (L.E j y).2 := by
    rw [← L.fst i y hsrc,Prod.mk.eta,trans,Function.comp_apply,Function.comp_apply,(L.E i).left_inv hsrc]
  change TrimmedAtlas.corrected (s (L.p y)) i (L.E i y).2 = N.trans j i
    ((s (L.p y)).2,TrimmedAtlas.corrected (s (L.p y)) j (L.trans i j (L.p y,(L.E i y).2))) at he
  rw [ht] at he
  apply (N.E i).injOn h1.2 h2.2
  have hh (k : ι) (hk : L.value s k y ∈ (N.E k).target) :
      N.E k (L.localMap N s k y) = L.value s k y := (N.E k).right_inv hk
  rw [hh i h1.1]
  apply Prod.ext
  · rw [N.fst i _ h2.2,← N.fst j (L.localMap N s j y) ((N.E j).map_target h2.1),hh j h2.1]
    rfl
  · exact he

theorem glue [T2Space Y] [Nonempty X] (hm : Function.Injective L.m) :
    ∃ H : Y → Z, (∀ x, H (L.m x) = N.m x) ∧
      ∀ x i, x ∈ (D.d i).inner (1/4) → ∀ᶠ y in 𝓝 (L.m x),
        H y ∈ (N.E i).source ∧ N.E i (H y) = L.value s i y ∧ N.p (H y) = (s (L.p y)).2 := by
  classical
  let H := fun y => if h : ∃ i, L.eligible i y then L.localMap N s h.choose y else N.m (Classical.arbitrary X)
  have hH (x : X) (i : ι) (hi : x ∈ (D.d i).inner (1/4)) :
      H =ᶠ[𝓝 (L.m x)] L.localMap N s i := by
    have hh : ∀ᶠ y in 𝓝 (L.m x), ∀ j, L.eligible j y → L.localMap N s i y = L.localMap N s j y := by
      apply eventually_all.mpr
      intro j
      by_cases hj : x ∈ (D.d j).inner (1/2)
      · exact (L.agree N hs ha hmatch (inner_up hi) hj).mono (fun _ e _ => e)
      · filter_upwards [L.refine_eligible hm x j] with y hy he
        exact (hj (hy he)).elim
    filter_upwards [hh,L.chosen hi] with y hy h
    have he : ∃ j, L.eligible j y := ⟨i,h⟩
    simp only [H,dite_eq_left he]
    exact (hy he.choose he.choose_spec).symm
  refine ⟨H,fun x => ?_,fun x i hi => ?_⟩
  · obtain ⟨i,hi⟩ := D.cover x
    exact (hH x i hi).self_of_nhds.trans (L.local_center N hs (inner_large (inner_up hi)))
  · filter_upwards [hH x i hi,L.local_valid N hs ha (inner_up hi) (inner_up hi)] with y hy h
    rw [hy]
    have he : N.E i (L.localMap N s i y) = L.value s i y := (N.E i).right_inv h.1
    exact ⟨h.2,he,(N.fst i _ h.2).symm.trans (congrArg Prod.fst he)⟩

end DiskFamily

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
