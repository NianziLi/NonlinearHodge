import ComplexFiberBundle.Geometry.HolomorphicConnections.SmoothRoutes

/-!
Li–Sheng, arXiv:2602.13838v3, Proposition 2.24, radial atlas argument.
Adjoin the base-path parameter to the ODE as a stationary coordinate.
Local chart evolution then supplies a smooth restart formula. Propagation
on the compact time interval gives smooth endpoint dependence in ambient
coordinates even when the initial data range over a fiber slice.
-/

open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval velocity)
open ComplexFiberBundle.Geometry.ParallelTransport

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.Radial
noncomputable section
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
universe u

section Germs
variable {Z E F G : Type*} [TopologicalSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smooth extension in the indicated ambient source coordinates. -/
def SmoothGerm (k : Z → E) (z : Z) (g : Z → F) : Prop :=
  ∃ H : E → F, ContDiffAt ℝ ∞ H (k z) ∧ g =ᶠ[𝓝 z] fun y => H (k y)

lemma SmoothGerm.cont {k : Z → E} {z : Z} {g : Z → F}
    (h : SmoothGerm k z g) (hk : ContinuousAt k z) : ContinuousAt g z := by
  obtain ⟨H,hH,he⟩ := h
  change Tendsto g (𝓝 z) (𝓝 (g z))
  rw [he.self_of_nhds]
  exact Tendsto.congr' he.symm (hH.continuousAt.comp hk)

lemma SmoothGerm.congr {k : Z → E} {z : Z} {g h : Z → F}
    (hg : SmoothGerm k z g) (he : h =ᶠ[𝓝 z] g) : SmoothGerm k z h := by
  obtain ⟨H,hH,he'⟩ := hg
  exact ⟨H,hH,he.trans he'⟩

lemma SmoothGerm.post {k : Z → E} {z : Z} {g : Z → F} {h : F → G}
    (hg : SmoothGerm k z g) (hh : ContDiffAt ℝ ∞ h (g z)) :
    SmoothGerm k z (fun y => h (g y)) := by
  obtain ⟨H,hH,he⟩ := hg
  rw [he.self_of_nhds] at hh
  refine ⟨fun v => h (H v),hh.comp _ hH,?_⟩
  filter_upwards [he] with y hy
  exact congrArg h hy

lemma SmoothGerm.pair {k : Z → E} {z : Z} {g : Z → F} {h : Z → G}
    (hg : SmoothGerm k z g) (hh : SmoothGerm k z h) :
    SmoothGerm k z (fun y => (g y,h y)) := by
  obtain ⟨L,hL,he⟩ := hg
  obtain ⟨M,hM,hf⟩ := hh
  refine ⟨fun v => (L v,M v),hL.prodMk hM,?_⟩
  filter_upwards [he,hf] with y hy hy'
  exact Prod.ext hy hy'

/-- The local extension criterion for maps into the smooth total space.
The source may be an open set, a level set, or a product with a level set. -/
def ModelSmoothAt (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Type*} [TopologicalSpace X] [ChartedSpace F X]
    (k : Z → E) (z : Z) (g : Z → X) : Prop :=
  ContinuousAt g z ∧ SmoothGerm k z (fun y => chartAt F (g z) (g y))

end Germs

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f}
  {Z E : Type*} [TopologicalSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : Z → E} {z : Z}

lemma adaptedGerm (P : ComplexBundle n m Y f) {g : Z → X}
    (hg : ModelSmoothAt (TotalModel n m) k z g) (i : S × Y)
    (hi : g z ∈ (P.chart i).source) :
    SmoothGerm k z (fun y => P.chart i (g y)) := by
  let e := chartAt (TotalModel n m) (g z)
  have h := hg.2.post (P.smooth_coordinates i (g z) hi).1
  refine h.congr ?_
  filter_upwards [hg.1.preimage_mem_nhds (e.open_source.mem_nhds
    (mem_chart_source (TotalModel n m) (g z)))] with y hy
  change P.chart i (g y) = P.chart i (e.symm (e (g y)))
  rw [e.left_inv hy]

private lemma fromAdapted (P : ComplexBundle n m Y f) {g : Z → X}
    (hk : ContinuousAt k z) (i : S × Y)
    (hs : ∀ᶠ y in 𝓝 z, g y ∈ (P.chart i).source)
    (hg : SmoothGerm k z (fun y => P.chart i (g y))) :
    ModelSmoothAt (TotalModel n m) k z g := by
  have hz := hs.self_of_nhds
  have hc : ContinuousAt (fun y => (P.chart i).symm (P.chart i (g y))) z :=
    Tendsto.comp ((P.chart i).symm.continuousAt ((P.chart i).map_source hz))
      (hg.cont hk)
  have he : (fun y => (P.chart i).symm (P.chart i (g y))) =ᶠ[𝓝 z] g := by
    filter_upwards [hs] with y hy
    exact (P.chart i).left_inv hy
  constructor
  · change Tendsto g (𝓝 z) (𝓝 (g z))
    rw [← he.self_of_nhds]
    exact Tendsto.congr' he hc
  · refine (hg.post (P.smooth_coordinates i (g z) hz).2).congr ?_
    filter_upwards [hs] with y hy
    change chartAt (TotalModel n m) (g z) (g y) =
      chartAt (TotalModel n m) (g z) ((P.chart i).symm (P.chart i (g y)))
    rw [(P.chart i).left_inv hy]

/-- A local coordinate representative of a family of paths, smooth jointly
in time and the stationary parameter, with uniform domains near the point. -/
def PathFamilyAt (n : ℕ) {S : Type u} [TopologicalSpace S] [ChartedSpace (Coord n) S]
    {Z : Type*} (v : Z → Coord n) (γ : Z → ℝ → S) (z : Z) : Prop :=
  ∀ (a : S) (r : ℝ), r ∈ timeInterval → γ z r ∈ (chartAt (Coord n) a).source →
    ∃ (D : Set ℝ) (W : Set (Coord n)) (σ : ℝ × Coord n → Coord n),
      IsOpen D ∧ r ∈ D ∧ IsOpen W ∧ v z ∈ W ∧ ContDiffOn ℝ ∞ σ (D ×ˢ W) ∧
      ∀ y, v y ∈ W → ∀ t ∈ D ∩ timeInterval,
        chartAt (Coord n) a (γ y t) = σ (t,v y)

lemma fixedFamily {γ : ℝ → S} (hg : SmoothBundlePath n γ) (v : Z → Coord n) (z : Z) :
    PathFamilyAt n v (fun _ => γ) z := by
  intro a r hr ha
  obtain ⟨D,σ,hD,hrD,hσ,he⟩ := hg.2 a r hr ha
  exact ⟨D,univ,fun p => σ p.1,hD,hrD,isOpen_univ,mem_univ _,
    hσ.comp contDiff_fst.contDiffOn (fun _ h => h.1),fun _ _ _ ht => he ht⟩

private lemma familySpeed {D : Set ℝ} {W : Set (Coord n)}
    {σ : ℝ × Coord n → Coord n} (hD : IsOpen D) (hW : IsOpen W)
    (hσ : ContDiffOn ℝ ∞ σ (D ×ˢ W)) :
    ∃ G : ℝ × Coord n → Coord n, ContDiffOn ℝ ∞ G (D ×ˢ W) ∧
      ∀ u ∈ W, ∀ t ∈ D ∩ timeInterval, ∀ p : ℝ → Coord n,
        EqOn p (fun s => σ (s,u)) (D ∩ timeInterval) → velocity p t = G (t,u) := by
  let G (q : ℝ × Coord n) := fderiv ℝ σ q (1,0)
  refine ⟨G,?_,?_⟩
  · intro q hq
    have h := hσ.contDiffAt ((hD.prod hW).mem_nhds hq)
    exact ((h.fderiv_right (by simp)).clm_apply contDiff_const.contDiffAt).contDiffWithinAt
  intro u hu t ht p he
  have h₁ : HasFDerivAt (fun r : ℝ => r)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℝ)) t := hasDerivAt_id' t
  have h₂ : HasFDerivAt (fun _ : ℝ => u)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (0 : Coord n)) t := hasDerivAt_const t u
  have hi : HasDerivAt (fun r : ℝ => (r,u)) ((1 : ℝ),(0 : Coord n)) t :=
    h₁.prodMk h₂
  have h := hσ.contDiffAt ((hD.prod hW).mem_nhds
    (show (t,u) ∈ D ×ˢ W from ⟨ht.1,hu⟩))
  have hd := (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hi
  have eq : p =ᶠ[𝓝[timeInterval] t] fun r => σ (r,u) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hD.mem_nhds ht.1),
      self_mem_nhdsWithin] with r hr hr'
    exact he ⟨hr,hr'⟩
  exact (changeDerivative ht.2 hd.hasDerivWithinAt eq).derivWithin (timeDiff t ht.2)

private lemma pairDerivative {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ → F} {q : ℝ → G}
    {a : F} {b : G} {J : Set ℝ} {t : ℝ}
    (hp : HasDerivWithinAt p a J t) (hq : HasDerivWithinAt q b J t) :
    HasDerivWithinAt (fun s => (p s,q s)) (a,b) J t := by
  exact hp.hasFDerivWithinAt.prodMk hq.hasFDerivWithinAt

private lemma familyEvolution (A : OneZeroConnection P) {v : Z → Coord n}
    {γ : Z → ℝ → S} (hf : PathFamilyAt n v γ z) (c : Z → ℝ → X)
    (hc : ∀ y, HorizontalOn A.toReal (γ y) timeInterval (c y))
    (r : ℝ) (hr : r ∈ timeInterval) :
    ∃ (i : S × Y) (I : Set ℝ) (B : Set (Coord n × TotalModel n m))
      (U : ℝ × ℝ × (Coord n × TotalModel n m) → Coord n × TotalModel n m),
      c z r ∈ (P.chart i).source ∧ IsOpen I ∧ r ∈ I ∧ IsOpen B ∧
      (v z,P.chart i (c z r)) ∈ B ∧ ContDiffOn ℝ ∞ U (I ×ˢ (I ×ˢ B)) ∧
      ∀ y, ∀ s ∈ I ∩ timeInterval, c y s ∈ (P.chart i).source →
        (v y,P.chart i (c y s)) ∈ B → ∀ t ∈ I ∩ timeInterval,
          c y t ∈ (P.chart i).source ∧
          P.chart i (c y t) = (U (s,t,(v y,P.chart i (c y s)))).2 := by
  obtain ⟨i,hi⟩ := P.covers (c z r)
  have hb : γ z r ∈ (chartAt (Coord n) i.1).source := by
    rw [← ((hc z).2 r hr).1]
    exact inBaseChart P i _ hi
  obtain ⟨D,W,σ,hD,hrD,hW,hzW,hσ,he⟩ := hf i.1 r hr hb
  obtain ⟨G,hG,hvel⟩ := familySpeed hD hW hσ
  let e : OpenPartialHomeomorph (Coord n × X) (Coord n × TotalModel n m) :=
    (OpenPartialHomeomorph.ofSet W hW).prod (P.chart i)
  let F (q : ℝ × (Coord n × TotalModel n m)) :=
    ((0 : Coord n),A.toReal.lift i q.2.2 (G (q.1,q.2.1)))
  have hF : ContDiffOn ℝ ∞ F (D ×ˢ e.target) := by
    intro q hq
    have hqW : q.2.1 ∈ W := hq.2.1
    have hqX : q.2.2 ∈ (P.chart i).target := hq.2.2
    have h₁ : ContDiffAt ℝ ∞
        (fun p : ℝ × (Coord n × TotalModel n m) => (p.1,p.2.1)) q :=
      contDiff_fst.contDiffAt.prodMk (contDiff_fst.contDiffAt.comp q contDiff_snd.contDiffAt)
    have h₂ : ContDiffAt ℝ ∞
        (fun p : ℝ × (Coord n × TotalModel n m) => p.2.2) q :=
      contDiff_snd.contDiffAt.comp q contDiff_snd.contDiffAt
    have h₃ := (hG.contDiffAt ((hD.prod hW).mem_nhds
      (show (q.1,q.2.1) ∈ D ×ˢ W from ⟨hq.1,hqW⟩))).comp q h₁
    have h₄ := ((liftRegular A i).contDiffAt
      ((P.chart i).open_target.mem_nhds hqX)).comp q h₂
    exact (contDiff_const.contDiffAt.prodMk (h₄.clm_apply h₃)).contDiffWithinAt
  obtain ⟨I,B,U,hI,hrI,hconv,hID,hB,hzB,hU,law⟩ :=
    localChartEvolution e D hD F hF r hrD (v z,c z r) ⟨hzW,hi⟩
  let B' := B ∩ (W ×ˢ (univ : Set (TotalModel n m)))
  refine ⟨i,I,B',U,hi,hI,hrI,hB.inter (hW.prod isOpen_univ),
    ⟨hzB,hzW,mem_univ _⟩,hU.mono ?_,?_⟩
  · intro q hq
    exact ⟨hq.1,hq.2.1,hq.2.2.1⟩
  intro y s hs hsy hsb t ht
  let J := I ∩ timeInterval
  let w (p : ℝ) := (v y,c y p)
  have hyW : v y ∈ W := hsb.2.1
  have hJ : Convex ℝ J := hconv.inter (convex_Icc 0 1)
  have hcont : ContinuousOn w J :=
    continuousOn_const.prodMk ((hc y).1.mono inter_subset_right)
  have hd (p : ℝ) (hp : p ∈ J) (hp' : w p ∈ e.source) :
      HasDerivWithinAt (fun q => e (w q)) (F (p,e (w p))) J p := by
    have hx : c y p ∈ (P.chart i).source := hp'.2
    have h := (((hc y).2 p hp.2).2 i hx).mono (show J ⊆ timeInterval from inter_subset_right)
    have hspeed := hvel (v y) hyW p ⟨hID hp.1,hp.2⟩
      (fun q => chartAt (Coord n) i.1 (γ y q)) (fun q hq => he y hyW q hq)
    rw [hspeed] at h
    have h0 : HasDerivWithinAt (fun _ : ℝ => v y) 0 J p := hasDerivWithinAt_const _ _ _
    exact pairDerivative h0 h
  have h := law J hJ inter_subset_left w hcont hd s hs ⟨hyW,hsy⟩ hsb.1 t ht
  exact ⟨h.1.2,congrArg Prod.snd h.2⟩

private lemma propagateSmooth (A : OneZeroConnection P) {v : Z → Coord n}
    {γ : Z → ℝ → S} (hk : ContinuousAt k z) (hv : SmoothGerm k z v)
    (hf : PathFamilyAt n v γ z) (c : Z → ℝ → X)
    (hc : ∀ y, HorizontalOn A.toReal (γ y) timeInterval (c y))
    (h0 : ModelSmoothAt (TotalModel n m) k z (fun y => c y 0)) :
    ModelSmoothAt (TotalModel n m) k z (fun y => c y 1) := by
  let Good (s : ℝ) := ModelSmoothAt (TotalModel n m) k z (fun y => c y s)
  have hall : ∀ t ∈ timeInterval, Good t := by
    have hconv : Convex ℝ timeInterval := convex_Icc 0 1
    refine propagateOnInterval hconv.isPreconnected Good ?_ zeroTime h0
    intro r hr
    obtain ⟨i,I,B,U,hi,hI,hrI,hB,hrB,hU,law⟩ := familyEvolution A hf c hc r hr
    let L : Set ℝ := {s | s ∈ I ∩ timeInterval ∧ c z s ∈ (P.chart i).source ∧
      (v z,P.chart i (c z s)) ∈ B}
    have hcr : Tendsto (c z) (𝓝[timeInterval] r) (𝓝 (c z r)) := (hc z).1 r hr
    have he : Tendsto (P.chart i) (𝓝 (c z r)) (𝓝 (P.chart i (c z r))) :=
      (P.chart i).continuousAt hi
    have hq : ContinuousWithinAt (fun s => P.chart i (c z s)) timeInterval r :=
      he.comp hcr
    have hp : ContinuousWithinAt (fun s => (v z,P.chart i (c z s))) timeInterval r :=
      continuousWithinAt_const.prodMk hq
    have hL : L ∈ 𝓝[timeInterval] r := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hI.mem_nhds hrI),self_mem_nhdsWithin,
        hcr.eventually ((P.chart i).open_source.eventually_mem hi),
        hp (hB.mem_nhds hrB)] with s hs hs' hx hb
      exact ⟨⟨hs,hs'⟩,hx,hb⟩
    have step (s : ℝ) (hs : s ∈ L) (t : ℝ) (ht : t ∈ L) (h : Good s) : Good t := by
      have hg := hv.pair (adaptedGerm P h i hs.2.1)
      have near : ∀ᶠ y in 𝓝 z, c y t ∈ (P.chart i).source ∧
          P.chart i (c y t) = (U (s,t,(v y,P.chart i (c y s)))).2 := by
        filter_upwards [h.1.preimage_mem_nhds ((P.chart i).open_source.mem_nhds hs.2.1),
          (hg.cont hk).preimage_mem_nhds (hB.mem_nhds hs.2.2)] with y hy hy'
        exact law y s hs.1 hy hy' t ht.1
      have hu : ContDiffAt ℝ ∞ U (s,t,(v z,P.chart i (c z s))) :=
        hU.contDiffAt ((hI.prod (hI.prod hB)).mem_nhds ⟨hs.1.1,ht.1.1,hs.2.2⟩)
      have hin : ContDiffAt ℝ ∞ (fun p : Coord n × TotalModel n m => (s,t,p))
          (v z,P.chart i (c z s)) :=
        contDiff_const.contDiffAt.prodMk (contDiff_const.contDiffAt.prodMk contDiff_id.contDiffAt)
      have hout : SmoothGerm k z (fun y => (U (s,t,(v y,P.chart i (c y s)))).2) :=
        ((hg.post hin).post hu).post contDiff_snd.contDiffAt
      exact fromAdapted P hk i (near.mono fun _ h => h.1)
        (hout.congr (near.mono fun _ h => h.2))
    have hrL : r ∈ L := ⟨⟨hrI,hr⟩,hi,hrB⟩
    filter_upwards [hL] with t ht
    first
    | exact ⟨step r hrL t ht,step t ht r hrL⟩
    | exact ⟨step t ht r hrL,step r hrL t ht⟩
  exact hall 1 oneTime

/-- Joint smoothness of endpoint evaluation for a parameterized collection
of horizontal lifts with smoothly varying initial values. -/
theorem smoothEndpoint (A : OneZeroConnection P) (hc : CompleteConnection A)
    {a b : Z → S} {v : Z → Coord n} (g : ∀ y, Route n (a y) (b y))
    (p : ∀ y, FiberAt f (a y)) (hk : ContinuousAt k z) (hv : SmoothGerm k z v)
    (hf : PathFamilyAt n v (fun y => (g y).path) z)
    (hp : ModelSmoothAt (TotalModel n m) k z (fun y => (p y).val)) :
    ModelSmoothAt (TotalModel n m) k z (fun y => (endpoint A hc (g y) (p y)).val) := by
  let c (y : Z) := Classical.choose (endpointLift A hc (g y) (p y))
  have h (y : Z) : c y 0 = (p y).val ∧
      HorizontalOn A.toReal (g y).path timeInterval (c y) ∧
      c y 1 = (endpoint A hc (g y) (p y)).val :=
    Classical.choose_spec (endpointLift A hc (g y) (p y))
  have h0 : (fun y => c y 0) = (fun y => (p y).val) := funext fun y => (h y).1
  have h1 : (fun y => c y 1) = (fun y => (endpoint A hc (g y) (p y)).val) :=
    funext fun y => (h y).2.2
  rw [← h1]
  exact propagateSmooth A hk hv hf c (fun y => (h y).2.1) (by rw [h0]; exact hp)

lemma smoothFixedEndpoint (A : OneZeroConnection P) (hc : CompleteConnection A)
    {a b : S} (g : Route n a b) (p : Z → FiberAt f a) (hk : ContinuousAt k z)
    (hp : ModelSmoothAt (TotalModel n m) k z (fun y => (p y).val)) :
    ModelSmoothAt (TotalModel n m) k z (fun y => (endpoint A hc g (p y)).val) := by
  have hv : SmoothGerm k z (fun _ => (0 : Coord n)) :=
    ⟨fun _ => 0,contDiff_const.contDiffAt,Eventually.of_forall fun _ => rfl⟩
  exact smoothEndpoint A hc (a := fun _ => a) (b := fun _ => b)
    (fun _ => g) p hk hv (fixedFamily g.smooth _ z) hp

end
end ComplexFiberBundle.Geometry.HolomorphicConnections.Radial
