import ComplexFiberBundle.Geometry.HodgeVariation.InjectiveDiskGraph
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


namespace Represents
variable {L : DiskFamily D A Y} {N : DiskFamily D B Z}
  {H : Y → Z} {s : A → Unknown ι B}
  (h : L.Represents N s H) {U : Set Y}

/-- A local inverse defined in ambient target coordinates. -/
def back (L : DiskFamily D A Y) (N : DiskFamily D B Z)
    (e : OpenPartialHomeomorph (A × ℂ) (A × ℂ)) (i : ι) (q : A × Z) :=
  (L.E i).symm (e.symm (N.readTarget i q))

variable (hs : s 0 = 0)
  {e : OpenPartialHomeomorph (A × ℂ) (A × ℂ)} (hf : ⇑e = liftChart s i)
  (hi : x ∈ (D.d i).inner (1/4)) (he : ((0:A),D.e i x) ∈ e.source)

include hs hf hi he
theorem back_limit :
    Tendsto (back L N e i) (𝓝 ((0:A),N.m x)) (𝓝 (L.m x)) := by
  have h' := inner_large (inner_up hi)
  have hn := N.mem i x h'
  have hc : ContinuousAt (N.readTarget i) ((0:A),N.m x) :=
    continuousAt_fst.prodMk (((N.E i).continuousAt hn).snd.comp (g := fun y => (N.E i y).2) (f := Prod.snd) continuousAt_snd)
  have heq : N.readTarget i ((0:A),N.m x) = (0,D.e i x) := by
    unfold readTarget
    rw [N.center i x h']
  have he' : e (0,D.e i x) = (0,D.e i x) := by rw [hf,liftChart_zero hs]
  have ht := hc.tendsto
  rw [heq,← he'] at ht
  have hw := (e.continuousAt_symm (e.map_source he)).tendsto.comp ht
  rw [e.left_inv he,← L.center i x h'] at hw
  have hz := L.mem i x h'
  have hv := ((L.E i).continuousAt_symm ((L.E i).map_source hz)).tendsto.comp hw
  rw [(L.E i).left_inv hz] at hv
  exact hv

include h
theorem back_properties (ho : IsOpen U) (hu : L.m x ∈ U) :
    ∀ᶠ q in 𝓝 ((0:A),N.m x),
      ContinuousAt (back L N e i) q ∧ N.readTarget i q ∈ e.target ∧
      back L N e i q ∈ (L.E i).source ∧
      L.E i (back L N e i q) = e.symm (N.readTarget i q) ∧
      back L N e i q ∈ U ∧
      (N.p q.2 = (s q.1).2 → L.graph H (back L N e i q) = q) := by
  have h' := inner_large (inner_up hi)
  have hn := N.mem i x h'
  have hc : ContinuousAt (N.readTarget i) ((0:A),N.m x) :=
    continuousAt_fst.prodMk (((N.E i).continuousAt hn).snd.comp (g := fun y => (N.E i y).2) (f := Prod.snd) continuousAt_snd)
  have heq : N.readTarget i ((0:A),N.m x) = (0,D.e i x) := by
    unfold readTarget
    rw [N.center i x h']
  have he' : e (0,D.e i x) = (0,D.e i x) := by rw [hf,liftChart_zero hs]
  have ht := hc.tendsto
  rw [heq,← he'] at ht
  have hw := (e.continuousAt_symm (e.map_source he)).tendsto.comp ht
  rw [e.left_inv he,← L.center i x h'] at hw
  have hz := L.mem i x h'
  have hv := back_limit (L := L) (N := N) hs hf hi he
  filter_upwards [ht.eventually (e.open_target.mem_nhds (e.map_source he)),
    hw.eventually ((L.E i).open_target.mem_nhds ((L.E i).map_source hz)),
    hv.eventually (ho.mem_nhds hu),hv.eventually (h.coords x i hi),
    hv.eventually (h.in_chart hi),
    (continuous_snd.tendsto ((0:A),N.m x)).eventually ((N.E i).open_source.mem_nhds hn)]
    with q hq hq' hU hcoord hchart hqz
  have htq : e.symm (N.readTarget i q) ∈ (L.E i).target := hq'
  have hm : L.E i (back L N e i q) = e.symm (N.readTarget i q) := (L.E i).right_inv htq
  refine ⟨?_,hq,(L.E i).map_target htq,hm,hU,?_⟩
  · have hd : ContinuousAt (N.readTarget i) q :=
      continuousAt_fst.prodMk (((N.E i).continuousAt hqz).snd.comp (g := fun y => (N.E i y).2) (f := Prod.snd) continuousAt_snd)
    exact ((L.E i).continuousAt_symm htq).comp (f := e.symm ∘ N.readTarget i)
      ((e.continuousAt_symm hq).comp hd)
  · intro hp
    rw [← hf,hm,e.right_inv hq] at hchart
    have hf₀ : L.p (back L N e i q) = q.1 := congrArg Prod.fst hchart
    apply Prod.ext hf₀
    apply (N.E i).injOn hcoord.1 hqz
    apply Prod.ext
    · change (N.E i (H (back L N e i q))).1 = (N.E i q.2).1
      rw [N.fst i _ hcoord.1,N.fst i _ hqz,hcoord.2.2,hf₀,hp]
    · have h2 := congrArg Prod.snd hchart
      exact h2

theorem reverse_near (ho : IsOpen U) (hu : L.m x ∈ U)
    {G : A × Z → Y} (hg : ∀ y ∈ U, G (L.graph H y) = y) :
    ∀ᶠ q in 𝓝 ((0:A),N.m x), N.p q.2 = (s q.1).2 →
      (ContinuousWithinAt G {r | N.p r.2 = (s r.1).2} q ∧ L.p (G q) = q.1 ∧ H (G q) = q.2) ∧
      (q.1,(N.E i q.2).2) ∈ e.target ∧ G q ∈ (L.E i).source ∧
        L.E i (G q) = e.symm (q.1,(N.E i q.2).2) := by
  have ht := h.back_properties hs hf hi he ho hu
  let P := {q : A × Z | N.p q.2 = (s q.1).2}
  have heq : ∀ᶠ q in 𝓝 ((0:A),N.m x), q ∈ P → G q = back L N e i q := by
    filter_upwards [ht] with q hq hp
    have hq' := hg _ hq.2.2.2.2.1
    rwa [hq.2.2.2.2.2 hp] at hq'
  filter_upwards [ht,heq.eventually_nhds] with q hq hq' hp
  have hgq := hq'.self_of_nhds hp
  have hcont : ContinuousWithinAt G P q := by
    apply hq.1.continuousWithinAt.congr_of_eventuallyEq _ hgq
    filter_upwards [mem_nhdsWithin_of_mem_nhds hq',self_mem_nhdsWithin] with r hr hr'
    exact hr hr'
  refine ⟨⟨hcont,?_⟩,?_⟩
  · rw [hgq]
    exact ⟨congrArg Prod.fst (hq.2.2.2.2.2 hp),congrArg Prod.snd (hq.2.2.2.2.2 hp)⟩
  · rw [hgq]
    exact ⟨hq.2.1,hq.2.2.1,hq.2.2.2.1⟩

end Represents

open Function
theorem relative_inverse [T2Space X] [CompactSpace X] [Nonempty X]
    [T2Space Y] [T2Space Z] [Fintype ι] [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    {s : A → Unknown ι B} (hs : s 0 = 0) (ha : AnalyticAt ℂ s 0)
    (hmatch : ∀ᶠ t in 𝓝 0, D.tangentAtlas.Matches L.trans (fun i j => N.trans j i) t (s t))
    (hm : Function.Injective L.m) (hn : Function.Injective N.m) :
    ∃ (H : Y → Z) (G : A × Z → Y),
      (∀ x, H (L.m x) = N.m x ∧ G (0,N.m x) = L.m x) ∧
      (∀ x, ∀ᶠ y in 𝓝 (L.m x),
        ContinuousAt H y ∧ N.p (H y) = (s (L.p y)).2 ∧ G (L.p y,H y) = y) ∧
      (∀ x, ∀ᶠ q in 𝓝 ((0:A),N.m x), N.p q.2 = (s q.1).2 →
        ContinuousWithinAt G {r | N.p r.2 = (s r.1).2} q ∧ L.p (G q) = q.1 ∧ H (G q) = q.2) ∧
      (∀ x i, x ∈ (D.d i).inner (1/4) → ∀ᶠ y in 𝓝 (L.m x),
        H y ∈ (N.E i).source ∧ N.E i (H y) = L.value s i y) ∧
      (∀ i, ∃ e : OpenPartialHomeomorph (A × ℂ) (A × ℂ), ⇑e = liftChart s i ∧
        (∀ q ∈ e.source, AnalyticAt ℂ e q ∧ AnalyticAt ℂ e.symm (e q)) ∧
        ∀ x ∈ (D.d i).inner (1/4), ∀ᶠ q in 𝓝 ((0:A),N.m x), N.p q.2 = (s q.1).2 →
          (q.1,(N.E i q.2).2) ∈ e.target ∧ G q ∈ (L.E i).source ∧
            L.E i (G q) = e.symm (q.1,(N.E i q.2).2)) := by
  obtain ⟨H,hH,hc⟩ := L.glue N hs ha hmatch hm
  have h : L.Represents N s H := ⟨hH,hc⟩
  obtain ⟨U,ho,hu,hj⟩ := h.uniform_injection ha hs hn
  let _ : Nonempty Y := Nonempty.map L.m inferInstance
  let G := invFunOn (L.graph H) U
  have hg : ∀ y ∈ U, G (L.graph H y) = y := hj.leftInvOn_invFunOn
  choose V hV hv e hsrc hf hi using liftChart_embedding hs ha
  have he (x : X) (i : ι) (hx : x ∈ (D.d i).inner (1/4)) :
      ((0:A),D.e i x) ∈ (e i).source := by
    rw [hsrc i]
    exact ⟨hv i,(inner_up hx).2⟩
  have hre (x : X) (i : ι) (hx : x ∈ (D.d i).inner (1/4)) :=
    h.reverse_near hs (hf i) hx (he x i hx) ho (hu ⟨x,rfl⟩) hg
  refine ⟨H,G,fun x => ⟨hH x,?_⟩,fun x => ?_,fun x => ?_,fun x i hx => ?_,
    fun i => ⟨e i,hf i,hi i,fun x hx => ?_⟩⟩
  · have hh : L.graph H (L.m x) = (0,N.m x) := Prod.ext (L.projection_zero x) (hH x)
    rw [← hh]
    exact hg _ (hu ⟨x,rfl⟩)
  · filter_upwards [h.local_cont ha x,ho.mem_nhds (hu (show L.m x ∈ Set.range L.m from ⟨x,rfl⟩))]
      with y hy hy'
    exact ⟨hy.1,hy.2,hg y hy'⟩
  · obtain ⟨i,hx⟩ := D.cover x
    exact (hre x i hx).mono (fun _ hq hp => (hq hp).1)
  · exact (h.coords x i hx).mono (fun _ hh => ⟨hh.1,hh.2.1⟩)
  · exact (hre x i hx).mono (fun _ hq hp => (hq hp).2)

end DiskFamily

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end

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
  {x : X} {i : ι}

def inPullbackChart (s : A → Unknown ι B) (i : ι) (q : A × ℂ) :=
  (q.1,(N.E i).symm ((s q.1).2,q.2))

variable [Fintype ι] [FiniteDimensional ℂ B] {s : A → Unknown ι B}

theorem analytic_forward {H : Y → Z} (ha : AnalyticAt ℂ s 0)
    (hi : x ∈ (D.d i).inner (1/4))
    (h : ∀ᶠ y in 𝓝 (L.m x), N.E i (H y) = L.value s i y) :
    AnalyticAt ℂ (N.E i ∘ H ∘ (L.E i).symm) (0,D.e i x) := by
  have hm := L.mem i x (inner_large (inner_up hi))
  have he := L.center i x (inner_large (inner_up hi))
  have ht := (L.E i).map_source hm
  rw [he] at ht
  have hv := ((L.E i).continuousAt_symm ht).tendsto
  have hu : (L.E i).symm (0,D.e i x) = L.m x := by rw [← he,(L.E i).left_inv hm]
  rw [hu] at hv
  have hz : ‖D.e i x‖ < 1 :=
    mem_ball_zero_iff.mp (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1) hi.2)
  have hh := liftChart_analytic ha i hz
  have hb : AnalyticAt ℂ (fun q : A × ℂ => (s q.1).2) (0,D.e i x) :=
    analyticAt_snd.comp (ha.comp (f := Prod.fst) analyticAt_fst)
  apply (hb.prod (analyticAt_snd.comp hh)).congr
  filter_upwards [hv.eventually h,(L.E i).open_target.mem_nhds ht] with q hq hq'
  have hp : L.p ((L.E i).symm q) = q.1 := by
    rw [← L.fst i _ ((L.E i).map_target hq'),(L.E i).right_inv hq']
  simp only [Function.comp_apply,hq,value,hp,(L.E i).right_inv hq',liftChart]

theorem analytic_backward {G : A × Z → Y} (hs : s 0 = 0) (ha : AnalyticAt ℂ s 0)
    (hi : x ∈ (D.d i).inner (1/4)) {e : OpenPartialHomeomorph (A × ℂ) (A × ℂ)}
    (he : ∀ q ∈ e.source, AnalyticAt ℂ e q ∧ AnalyticAt ℂ e.symm (e q))
    (h : ∀ᶠ q in 𝓝 ((0:A),N.m x), N.p q.2 = (s q.1).2 →
      (q.1,(N.E i q.2).2) ∈ e.target ∧
      L.E i (G q) = e.symm (q.1,(N.E i q.2).2)) :
    AnalyticAt ℂ (L.E i ∘ G ∘ N.inPullbackChart s i) (0,D.e i x) := by
  have hh := inner_large (inner_up hi)
  have heq : N.readTarget i ((0:A),N.m x) = (0,D.e i x) := by
    unfold readTarget
    rw [N.center i x hh]
  have h₀ : N.p (N.m x) = (s 0).2 := by rw [N.projection_zero,hs]; rfl
  have ht : ((0:A),D.e i x) ∈ e.target := heq ▸ (show N.readTarget i ((0:A),N.m x) ∈ e.target
    from (h.self_of_nhds h₀).1)
  have hv := (he _ (e.map_target ht)).2
  rw [e.right_inv ht] at hv
  have hm := N.mem i x hh
  have hn := (N.E i).map_source hm
  have hc : ContinuousAt (fun q : A × ℂ => ((s q.1).2,q.2)) (0,D.e i x) :=
    ((ha.continuousAt.comp (f := Prod.fst) continuousAt_fst).snd).prodMk continuousAt_snd
  have hq := hc.tendsto
  have hv' : ((s 0).2,D.e i x) = N.E i (N.m x) := by rw [N.center i x hh,hs];rfl
  rw [hv'] at hq
  have hs' := ((N.E i).continuousAt_symm hn).tendsto.comp hq
  rw [(N.E i).left_inv hm] at hs'
  have hy : Tendsto (N.inPullbackChart s i) (𝓝 (0,D.e i x)) (𝓝 ((0:A),N.m x)) :=
    (continuous_fst.tendsto _).prodMk_nhds hs'
  apply hv.congr
  filter_upwards [hy.eventually h,hq.eventually ((N.E i).open_target.mem_nhds hn)] with q hq hq'
  have he' : N.E i (N.inPullbackChart s i q).2 = ((s q.1).2,q.2) := (N.E i).right_inv hq'
  have hp : N.p (N.inPullbackChart s i q).2 = (s q.1).2 :=
    (N.fst i _ ((N.E i).map_target hq')).symm.trans (congrArg Prod.fst he')
  have hl := (hq hp).2
  rw [he'] at hl
  exact hl.symm


/-- Glued relative biholomorphism at the central fibers, with both
directions expressed holomorphically in actual local charts. -/
theorem relative_analytic [T2Space X] [CompactSpace X] [Nonempty X]
    [T2Space Y] [T2Space Z] [FiniteDimensional ℂ A]
    (hs : s 0 = 0) (ha : AnalyticAt ℂ s 0)
    (hmatch : ∀ᶠ t in 𝓝 0, D.tangentAtlas.Matches L.trans (fun i j => N.trans j i) t (s t))
    (hm : Function.Injective L.m) (hn : Function.Injective N.m) :
    ∃ (H : Y → Z) (G : A × Z → Y),
      (∀ x, H (L.m x) = N.m x ∧ G (0,N.m x) = L.m x) ∧
      (∀ x, ∀ᶠ y in 𝓝 (L.m x),
        ContinuousAt H y ∧ N.p (H y) = (s (L.p y)).2 ∧ G (L.p y,H y) = y) ∧
      (∀ x, ∀ᶠ q in 𝓝 ((0:A),N.m x), N.p q.2 = (s q.1).2 →
        ContinuousWithinAt G {r | N.p r.2 = (s r.1).2} q ∧ L.p (G q) = q.1 ∧ H (G q) = q.2) ∧
      ∀ x i, x ∈ (D.d i).inner (1/4) →
        AnalyticAt ℂ (N.E i ∘ H ∘ (L.E i).symm) (0,D.e i x) ∧
        AnalyticAt ℂ (L.E i ∘ G ∘ N.inPullbackChart s i) (0,D.e i x) := by
  obtain ⟨H,G,h0,h1,h2,h3,h4⟩ := L.relative_inverse N hs ha hmatch hm hn
  refine ⟨H,G,h0,h1,h2,fun x i hi => ⟨?_,?_⟩⟩
  · exact L.analytic_forward N ha hi ((h3 x i hi).mono fun _ h => h.2)
  · obtain ⟨e,_,he,hg⟩ := h4 i
    exact L.analytic_backward N hs ha hi he
      ((hg x hi).mono fun _ h hp => ⟨(h hp).1,(h hp).2.2⟩)

end DiskFamily

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
