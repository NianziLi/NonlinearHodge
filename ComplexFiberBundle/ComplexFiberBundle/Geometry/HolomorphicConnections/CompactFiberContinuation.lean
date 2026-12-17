import ComplexFiberBundle.Geometry.HolomorphicConnections.AdaptedHorizontalLift
import ComplexFiberBundle.Geometry.ParallelTransport.CompactFiberCompleteness

/-!
Li–Sheng, Connections, metrics and Higgs fields on complex fiber bundles,
arXiv:2602.13838v3, proof of Proposition 2.24, compact-fiber converse.

The supplied bundle charts give properness by the compact-fiber
trivialization theorem. Compactness of the path pullback then makes the
local restart interval uniform. Uniqueness joins the local solutions
and permits continuation in either direction, including both endpoints.
-/

open TopologicalSpace Set Filter
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval)
open ComplexFiberBundle.Geometry.ParallelTransport
open NonlinearHodge.PaperGeometry.ProperHorizontalLift

namespace ComplexFiberBundle.Geometry.HolomorphicConnections

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f}

private theorem properProjection (P : ComplexBundle n m Y f) [ConnectedSpace S]
    (hcompact : ∀ s : S, IsCompact (f ⁻¹' ({s} : Set S))) :
    IsProperMap f ∧ ∀ K : Set S, IsCompact K → IsCompact (f ⁻¹' K) := by
  let s : S := Classical.choice (inferInstance : Nonempty S)
  have hs : f ⁻¹' ({s} : Set S) ⊆ (P.triv s).source := by
    rw [P.triv_source s]
    intro x hx
    change f x = s at hx
    change f x ∈ P.patch s
    rw [hx]
    exact P.mem_patch s
  have he : (fun x : X => (P.triv s x).2) '' (f ⁻¹' ({s} : Set S)) =
      (univ : Set Y) := by
    refine Subset.antisymm (subset_univ _) ?_
    intro y _
    have hty : (s,y) ∈ (P.triv s).target := by
      rw [P.triv_target s]
      exact ⟨P.mem_patch s,mem_univ y⟩
    have hpre := (P.triv s).map_target hty
    rw [P.triv_source s] at hpre
    have hfix := (P.triv s).right_inv hty
    exact ⟨(P.triv s).symm (s,y),
      (P.triv_proj s _ hpre).symm.trans (congrArg Prod.fst hfix),
      congrArg Prod.snd hfix⟩
  have hY : IsCompact (univ : Set Y) := by
    rw [← he]
    exact (hcompact s).image_of_continuousOn ((P.triv s).continuousOn.mono hs).snd
  letI : CompactSpace Y := ⟨hY⟩
  letI : LocallyCompactSpace S := by
    apply ChartedSpace.locallyCompactSpace (Coord n)
  have atlas : ∀ b : S, ∃ e : Bundle.Trivialization Y f, b ∈ e.baseSet := by
    intro b
    let e : Bundle.Trivialization Y f :=
      { (P.triv b) with
        baseSet := P.patch b
        open_baseSet := P.open_patch b
        source_eq := P.triv_source b
        target_eq := P.triv_target b
        proj_toFun := by
          intro x hx
          change x ∈ (P.triv b).source at hx
          rw [P.triv_source b] at hx
          exact P.triv_proj b x hx }
    exact ⟨e,P.mem_patch b⟩
  have hp := isProperMap_of_compactFiber atlas
  exact ⟨hp,(isProperMap_iff_isCompact_preimage.mp hp).2⟩

/-- Maximality is taken among interval solutions through the prescribed
point and time, ordered by extension of their graphs inside the unit
interval. Values of the representing functions off their domains play
no role in this order. -/
def IsMaximalHorizontalSolution (R : RealSplitting P) (γ : ℝ → S)
    (t₀ : ℝ) (x₀ : X) (J : Set ℝ) (c : ℝ → X) : Prop :=
  J ⊆ timeInterval ∧ Convex ℝ J ∧ t₀ ∈ J ∧ c t₀ = x₀ ∧ HorizontalOn R γ J c ∧
  ∀ (K : Set ℝ) (d : ℝ → X), J ⊆ K → K ⊆ timeInterval → Convex ℝ K →
    HorizontalOn R γ K d → EqOn c d J → K ⊆ J

variable {γ : ℝ → S} {R : RealSplitting P}

private theorem compactPullback (hp : IsProperMap f) (hg : SmoothBundlePath n γ) :
    IsCompact {q : ℝ × X | q.1 ∈ timeInterval ∧ f q.2 = γ q.1} := by
  let cap : ℝ → ℝ := fun r => max 0 (min r 1)
  have hc : Continuous cap := continuous_const.max (continuous_id.min continuous_const)
  have hm (r : ℝ) : cap r ∈ timeInterval :=
    ⟨le_max_left ..,max_le zero_le_one (min_le_right ..)⟩
  have he (r : ℝ) (hr : r ∈ timeInterval) : cap r = r := by
    change max (0 : ℝ) (min r 1) = r
    rw [min_eq_left hr.2,max_eq_right hr.1]
  have hγ : Continuous (γ ∘ cap) :=
    continuousOn_univ.mp (hg.1.comp hc.continuousOn (fun r _ => hm r))
  have hset : {q : ℝ × X | q.1 ∈ timeInterval ∧ f q.2 = γ q.1} =
      {q : ℝ × X | q.1 ∈ timeInterval ∧ f q.2 = (γ ∘ cap) q.1} := by
    ext q
    constructor
    · rintro ⟨ht,hx⟩
      exact ⟨ht,by simpa only [Function.comp_apply,he q.1 ht] using hx⟩
    · rintro ⟨ht,hx⟩
      exact ⟨ht,by simpa only [Function.comp_apply,he q.1 ht] using hx⟩
  rw [hset]
  exact compact_pathGraph f (γ ∘ cap) hp hγ

private theorem uniformRestart (R : RealSplitting P) (hp : IsProperMap f)
    (hg : SmoothBundlePath n γ) :
    ∃ a > (0 : ℝ), ∀ t ∈ timeInterval, ∀ x : X, f x = γ t →
      ∃ c : ℝ → X, c t = x ∧
        ∀ r ∈ timeInterval, dist r t < a → HorizontalAtTime R γ c r := by
  let G : Set (ℝ × X) := {q | q.1 ∈ timeInterval ∧ f q.2 = γ q.1}
  have hG : IsCompact G := compactPullback hp hg
  let sol (a : ℝ) (q : ℝ × X) : Prop :=
    ∃ c : ℝ → X, c q.1 = q.2 ∧
      ∀ r ∈ timeInterval, dist r q.1 < a → HorizontalAtTime R γ c r
  have mono {a b : ℝ} {q : ℝ × X} (hab : a ≤ b) (h : sol b q) : sol a q := by
    obtain ⟨c,hc,hd⟩ := h
    exact ⟨c,hc,fun r hr hne => hd r hr (hne.trans_le hab)⟩
  have hstep : ∃ a > (0 : ℝ), ∀ q ∈ G, q ∈ G → sol a q := by
    apply hG.induction_on (p := fun W =>
      ∃ a > (0 : ℝ), ∀ q ∈ W, q ∈ G → sol a q)
    · exact ⟨1,zero_lt_one,fun _ h => False.elim h⟩
    · rintro A B hAB ⟨a,ha,h⟩
      exact ⟨a,ha,fun q hq => h q (hAB hq)⟩
    · rintro A B ⟨a,ha,hA⟩ ⟨b,hb,hB⟩
      refine ⟨min a b,lt_min ha hb,?_⟩
      intro q hq hqG
      rcases hq with hq | hq
      · exact mono (min_le_left ..) (hA q hq hqG)
      · exact mono (min_le_right ..) (hB q hq hqG)
    · rintro ⟨t,x⟩ htx
      obtain ⟨a,ha,hnear⟩ := horizontalLiftNearPoint R hg t htx.1 x htx.2
      let W : Set (ℝ × X) := {q | q.1 ∈ timeInterval → f q.2 = γ q.1 → sol a q}
      have hn : W ∈ 𝓝 (t,x) := hnear
      refine ⟨W,mem_nhdsWithin_of_mem_nhds hn,a,ha,?_⟩
      intro q hq hqG
      have hw : q ∈ W := by
        first
        | exact hq
        | exact hq.1
        | exact hq.2
      exact hw hqG.1 hqG.2
  obtain ⟨a,ha,h⟩ := hstep
  exact ⟨a,ha,fun t ht x hx => h (t,x) ⟨ht,hx⟩ ⟨ht,hx⟩⟩

/-- Relatively open intervals allow a join to preserve the equation with
respect to the original time interval even at its two endpoints. -/
private structure Window (J : Set ℝ) : Prop where
  withinTime : J ⊆ timeInterval
  between : ∀ {u v : ℝ}, u ∈ J → v ∈ J → Icc u v ⊆ J
  near : ∀ {t : ℝ}, t ∈ J → J ∈ 𝓝[timeInterval] t

private theorem windowConvex {J : Set ℝ} (hJ : Window J) : Convex ℝ J := by
  intro u hu v hv a b ha hb hab
  change a * u + b * v ∈ J
  have eu : a * u + b * u = u := by rw [← add_mul,hab,one_mul]
  have ev : a * v + b * v = v := by rw [← add_mul,hab,one_mul]
  rcases le_total u v with h | h
  · refine hJ.between hu hv ⟨?_,?_⟩
    · linarith only [eu,mul_le_mul_of_nonneg_left h hb]
    · linarith only [ev,mul_le_mul_of_nonneg_left h ha]
  · refine hJ.between hv hu ⟨?_,?_⟩
    · linarith only [ev,mul_le_mul_of_nonneg_left h ha]
    · linarith only [eu,mul_le_mul_of_nonneg_left h hb]

private theorem ballWindow (s a : ℝ) : Window (timeInterval ∩ Metric.ball s a) := by
  refine ⟨inter_subset_left,?_,?_⟩
  · intro u v hu hv r hr
    refine ⟨⟨hu.1.1.trans hr.1,hr.2.trans hv.1.2⟩,?_⟩
    have hu' : dist u s < a := hu.2
    have hv' : dist v s < a := hv.2
    change dist r s < a
    rw [Real.dist_eq,abs_lt] at hu' hv' ⊢
    exact ⟨by linarith only [hu'.1,hr.1],by linarith only [hv'.2,hr.2]⟩
  · intro t ht
    exact inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds ht.2))

private theorem unionWindow {J K : Set ℝ} (hJ : Window J) (hK : Window K)
    {s : ℝ} (hs : s ∈ J ∩ K) : Window (J ∪ K) := by
  refine ⟨union_subset hJ.withinTime hK.withinTime,?_,?_⟩
  · intro u v hu hv r hr
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact Or.inl (hJ.between hu hv hr)
    · rcases le_total r s with h | h
      · exact Or.inl (hJ.between hu hs.1 ⟨hr.1,h⟩)
      · exact Or.inr (hK.between hs.2 hv ⟨h,hr.2⟩)
    · rcases le_total r s with h | h
      · exact Or.inr (hK.between hu hs.2 ⟨hr.1,h⟩)
      · exact Or.inl (hJ.between hs.1 hv ⟨h,hr.2⟩)
    · exact Or.inr (hK.between hu hv hr)
  · intro t ht
    rcases ht with ht | ht
    · exact mem_of_superset (hJ.near ht) subset_union_left
    · exact mem_of_superset (hK.near ht) subset_union_right

private theorem replaceLocal {c d : ℝ → X} {t : ℝ}
    (hc : HorizontalAtTime R γ c t) (he : d t = c t)
    (hne : d =ᶠ[𝓝[timeInterval] t] c) : HorizontalAtTime R γ d t := by
  constructor
  · have h : Tendsto c (𝓝[timeInterval] t) (𝓝 (c t)) := hc.continuous
    show Tendsto d (𝓝[timeInterval] t) (𝓝 (d t))
    rw [he]
    exact h.congr' hne.symm
  · rw [he]
    exact hc.projects
  · intro i hi
    rw [he] at hi
    rw [he]
    refine (hc.equation i hi).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hne] with r hr
      exact congrArg (fun x => P.chart i x) hr
    · exact congrArg (fun x => P.chart i x) he

private theorem liftOnOfAt {J : Set ℝ} {c : ℝ → X} (hJ : J ⊆ timeInterval)
    (h : ∀ r ∈ J, HorizontalAtTime R γ c r) : HorizontalOn R γ J c := by
  refine ⟨fun r hr => (h r hr).continuous.mono hJ,?_⟩
  intro r hr
  exact ⟨(h r hr).projects,fun i hi => ((h r hr).equation i hi).mono hJ⟩

private theorem joinLifts (hg : SmoothBundlePath n γ)
    {J K : Set ℝ} (hJ : Window J) (hK : Window K)
    {s : ℝ} (hs : s ∈ J ∩ K) {c d : ℝ → X}
    (hc : ∀ r ∈ J, HorizontalAtTime R γ c r)
    (hd : ∀ r ∈ K, HorizontalAtTime R γ d r) (h0 : c s = d s) :
    ∃ e : ℝ → X, EqOn e c J ∧ EqOn e d K ∧
      ∀ r ∈ J ∪ K, HorizontalAtTime R γ e r := by
  classical
  have hsub : J ∩ K ⊆ timeInterval := fun _ hr => hJ.withinTime hr.1
  have heq : EqOn c d (J ∩ K) :=
    uniqueOnInterval hg.smoothBase hsub ((windowConvex hJ).inter (windowConvex hK))
      (liftOnOfAt hsub (fun r hr => hc r hr.1))
      (liftOnOfAt hsub (fun r hr => hd r hr.2)) hs h0
  let e : ℝ → X := fun r => if r ∈ J then c r else d r
  have heJ : EqOn e c J := fun _ hr => if_pos hr
  have heK : EqOn e d K := by
    intro r hr
    by_cases hj : r ∈ J
    · exact (heJ hj).trans (heq ⟨hj,hr⟩)
    · exact if_neg hj
  have transfer {D : Set ℝ} (hD : Window D) {p : ℝ → X}
      (hp : ∀ r ∈ D, HorizontalAtTime R γ p r) (he : EqOn e p D)
      (r : ℝ) (hr : r ∈ D) : HorizontalAtTime R γ e r := by
    refine replaceLocal (hp r hr) (he hr) ?_
    filter_upwards [hD.near hr] with v hv
    exact he hv
  refine ⟨e,heJ,heK,?_⟩
  intro r hr
  rcases hr with hr | hr
  · exact transfer hJ hc heJ r hr
  · exact transfer hK hd heK r hr

private theorem globalHorizontal (R : RealSplitting P) (hp : IsProperMap f)
    (hg : SmoothBundlePath n γ) {a : ℝ} (ha : a ∈ timeInterval)
    {x : X} (hx : f x = γ a) :
    ∃ c : ℝ → X, c a = x ∧ HorizontalOn R γ timeInterval c := by
  obtain ⟨ε,hε,step⟩ := uniformRestart R hp hg
  let reach (t : ℝ) : Prop :=
    ∃ (J : Set ℝ) (c : ℝ → X), Window J ∧ a ∈ J ∧ t ∈ J ∧ c a = x ∧
      ∀ r ∈ J, HorizontalAtTime R γ c r
  have jump {s t : ℝ} (ht : t ∈ timeInterval) (hne : dist t s < ε)
      (h : reach s) : reach t := by
    obtain ⟨J,c,hJ,haJ,hs,hcx,hc⟩ := h
    obtain ⟨d,hd0,hd⟩ := step s (hJ.withinTime hs) (c s) (hc s hs).projects
    let K := timeInterval ∩ Metric.ball s ε
    have hK : Window K := ballWindow s ε
    have hboth : s ∈ J ∩ K := ⟨hs,hJ.withinTime hs,Metric.mem_ball_self hε⟩
    have hdK : ∀ r ∈ K, HorizontalAtTime R γ d r := fun r hr => hd r hr.1 hr.2
    obtain ⟨e,heJ,_,he⟩ := joinLifts hg hJ hK hboth hc hdK hd0.symm
    exact ⟨J ∪ K,e,unionWindow hJ hK hboth,Or.inl haJ,Or.inr ⟨ht,hne⟩,
      (heJ haJ).trans hcx,he⟩
  have hstart : reach a := by
    obtain ⟨c,hc0,hc⟩ := step a ha x hx
    have ha' : a ∈ timeInterval ∩ Metric.ball a ε := ⟨ha,Metric.mem_ball_self hε⟩
    exact ⟨_,c,ballWindow a ε,ha',ha',hc0,fun r hr => hc r hr.1 hr.2⟩
  have hconv : Convex ℝ timeInterval := convex_Icc 0 1
  have hall : ∀ t ∈ timeInterval, reach t := by
    refine propagateOnInterval hconv.isPreconnected reach ?_ ha hstart
    intro s hs
    have hnear : ∀ᶠ t in 𝓝[timeInterval] s, dist t s < ε :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hε)
    filter_upwards [self_mem_nhdsWithin,hnear] with t ht hts
    have hst : dist s t < ε := by rw [dist_comm]; exact hts
    exact ⟨jump ht hts,jump hs hst⟩
  obtain ⟨J,c,hJ,haJ,h0,hcx,hc⟩ := hall 0 ⟨le_rfl,zero_le_one⟩
  obtain ⟨K,d,hK,haK,h1,hdx,hd⟩ := hall 1 ⟨zero_le_one,le_rfl⟩
  have hboth : a ∈ J ∩ K := ⟨haJ,haK⟩
  obtain ⟨e,heJ,_,he⟩ := joinLifts hg hJ hK hboth hc hd (hcx.trans hdx.symm)
  have hcover : timeInterval ⊆ J ∪ K :=
    (unionWindow hJ hK hboth).between (u := 0) (v := 1) (Or.inl h0) (Or.inr h1)
  exact ⟨e,(heJ haJ).trans hcx,
    liftOnOfAt (J := timeInterval) Subset.rfl (fun r hr => he r (hcover hr))⟩

/-- Properness and continuation for a complex fiber bundle with compact
fibers. For every smooth real splitting and smooth closed-interval path,
a maximal solution exists through each prescribed initial condition.
Every maximal solution has the entire unit interval as its domain and
agrees there with the constructed solution. -/
theorem compactFiberContinuation (P : ComplexBundle n m Y f) [ConnectedSpace S]
    (hcompact : ∀ s : S, IsCompact (f ⁻¹' ({s} : Set S))) :
    (∀ K : Set S, IsCompact K → IsCompact (f ⁻¹' K)) ∧
    ∀ (R : RealSplitting P) (γ : ℝ → S), SmoothBundlePath n γ →
      ∀ t₀ ∈ timeInterval, ∀ x₀ : X, f x₀ = γ t₀ →
        ∃ c : ℝ → X, IsMaximalHorizontalSolution R γ t₀ x₀ timeInterval c ∧
          ∀ (J : Set ℝ) (d : ℝ → X), IsMaximalHorizontalSolution R γ t₀ x₀ J d →
            J = timeInterval ∧ EqOn d c J := by
  obtain ⟨hp,hK⟩ := properProjection P hcompact
  refine ⟨hK,?_⟩
  intro R γ hg t₀ ht₀ x₀ hx₀
  obtain ⟨c,hc0,hc⟩ := globalHorizontal R hp hg ht₀ hx₀
  have hconv : Convex ℝ timeInterval := convex_Icc 0 1
  refine ⟨c,⟨Subset.rfl,hconv,ht₀,hc0,hc,?_⟩,?_⟩
  · intro K d _ hsub _ _ _
    exact hsub
  · rintro J d ⟨hJ,hcJ,htJ,hd0,hd,hmax⟩
    have hrestrict : HorizontalOn R γ J c := by
      refine ⟨hc.1.mono hJ,?_⟩
      intro t ht
      exact ⟨(hc.2 t (hJ ht)).1,
        fun i hi => ((hc.2 t (hJ ht)).2 i hi).mono hJ⟩
    have he := uniqueOnInterval hg.smoothBase hJ hcJ hd hrestrict htJ (hd0.trans hc0.symm)
    exact ⟨Subset.antisymm hJ (hmax timeInterval c hJ Subset.rfl hconv hc he),he⟩

end ComplexFiberBundle.Geometry.HolomorphicConnections
