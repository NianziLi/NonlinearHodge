import ComplexFiberBundle.Geometry.KahlerFibrations.KahlerLiftCurves

/-! Li–Sheng, proof of Proposition 4.10 and the radial construction of
Lemma 3.15. Adjoining the constant path parameter to the real ODE permits
continuation of smoothness through successive moving bundle charts. -/

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval)
open ComplexFiberBundle.Geometry.ParallelTransport

namespace ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport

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
  {f : X → S} {P : ComplexBundle n m Y f} {A : OneZeroConnection P}
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Real smoothness at a parameter in the adapted total-space charts. -/
def Plot (P : ComplexBundle n m Y f) (x : Q → X) (a : Q) : Prop :=
  ContinuousAt x a ∧ ∀ i, x a ∈ (P.chart i).source →
    ContDiffAt ℝ ∞ (fun q => P.chart i (x q)) a

lemma transitionSmooth (P : ComplexBundle n m Y f) (i j : S × Y) (x : X)
    (hi : x ∈ (P.chart i).source) (hj : x ∈ (P.chart j).source) :
    ContDiffAt ℝ ∞ (fun z => P.chart j ((P.chart i).symm z)) (P.chart i x) := by
  let e := P.chart i
  let d := chartAt (TotalModel n m) x
  let k := P.chart j
  have a : ContDiffAt ℝ ∞ (fun z => d (e.symm z)) (e x) :=
    (P.smooth_coordinates i x hi).2
  have b : ContDiffAt ℝ ∞ (fun z => k (d.symm z)) (d (e.symm (e x))) := by
    rw [e.left_inv hi]
    exact (P.smooth_coordinates j x hj).1
  have hm : e.symm (e x) ∈ d.source := by
    rw [e.left_inv hi]
    exact mem_chart_source _ _
  apply (b.comp (e x) a).congr_of_eventuallyEq
  filter_upwards [(e.symm.continuousAt (e.map_source hi)).eventually
    (d.open_source.eventually_mem hm)] with z hz
  change k (e.symm z) = k (d.symm (d (e.symm z)))
  rw [d.left_inv hz]

lemma plotOfChart {x : Q → X} {a : Q} {i : S × Y}
    (near : ∀ᶠ q in 𝓝 a, x q ∈ (P.chart i).source)
    (hd : ContDiffAt ℝ ∞ (fun q => P.chart i (x q)) a) : Plot P x a := by
  let e := P.chart i
  have hi := near.self_of_nhds
  have h : Tendsto (fun q => e.symm (e (x q))) (𝓝 a) (𝓝 (e.symm (e (x a)))) :=
    (e.symm.continuousAt (e.map_source hi)).tendsto.comp hd.continuousAt.tendsto
  rw [e.left_inv hi] at h
  refine ⟨h.congr' (near.mono fun _ hq => e.left_inv hq),?_⟩
  intro j hj
  apply ((transitionSmooth P i j _ hi hj).comp a hd).congr_of_eventuallyEq
  filter_upwards [near] with q hq
  change P.chart j (x q) = P.chart j (e.symm (e (x q)))
  rw [e.left_inv hq]

/-- A single evolution compares every nearby lifted curve, including
curves whose containment in this chart is known only at its starting time. -/
theorem localTube (A : OneZeroConnection P) {θ : Q → Coord n} {g : Q → ℝ → S}
    {a : Q} (hθ : ContDiffAt ℝ ∞ θ a) (hg : Family n θ g a)
    (p : ℝ) (hp : p ∈ timeInterval) (x : X) (hx : f x = g a p)
    (i : S × Y) (hi : x ∈ (P.chart i).source) :
    ∃ (K : Set ℝ) (B : Set (Coord n × TotalModel n m))
      (U : ℝ × ℝ × Coord n × TotalModel n m → TotalModel n m),
      IsOpen K ∧ p ∈ K ∧ Convex ℝ K ∧ IsOpen B ∧ (θ a,P.chart i x) ∈ B ∧
      ContDiffOn ℝ ∞ U (K ×ˢ (K ×ˢ B)) ∧
      ∀ᶠ q in 𝓝 a, ∀ c : ℝ → X, Lifts A (g q) c →
        ∀ s ∈ K ∩ timeInterval, c s ∈ (P.chart i).source → (θ q,P.chart i (c s)) ∈ B →
        ∀ t ∈ K ∩ timeInterval, c t ∈ (P.chart i).source ∧
          P.chart i (c t) = U (s,t,θ q,P.chart i (c s)) := by
  have hb : g a p ∈ (chartAt (Coord n) i.1).source := by
    rw [← hx]
    exact P.inBase i x hi
  obtain ⟨D,R,G,hD,hpD,hR,haR,hG,agree⟩ := hg p hp i.1 hb
  let V := direction G (1,0)
  let e : OpenPartialHomeomorph (Coord n × X) (Coord n × TotalModel n m) :=
    (OpenPartialHomeomorph.ofSet R hR).prod (P.chart i)
  let W : ℝ × Coord n × TotalModel n m → Coord n × TotalModel n m :=
    fun w => (0,field A i (V (w.1,w.2.1)) w.2.2)
  have hw : ContDiffOn ℝ ∞ W (D ×ˢ e.target) := by
    intro w hm
    have hr : w.2.1 ∈ R ∧ w.2.2 ∈ (P.chart i).target := hm.2
    have dv : ContDiffAt ℝ ∞ V (w.1,w.2.1) :=
      smoothDirection (hG.contDiffAt ((hD.prod hR).mem_nhds ⟨hm.1,hr.1⟩)) _
    have inner : ContDiffAt ℝ ∞ (fun z : ℝ × Coord n × TotalModel n m =>
        (z.2.2,V (z.1,z.2.1))) w :=
      (contDiff_snd.comp contDiff_snd).contDiffAt.prodMk
        (dv.comp w (contDiff_fst.contDiffAt.prodMk
          (contDiff_fst.comp contDiff_snd).contDiffAt))
    have dc := realCoefficientSmooth A i _ hr.2 (V (w.1,w.2.1))
    exact (contDiff_const.contDiffAt.prodMk (dc.comp w inner)).contDiffWithinAt
  obtain ⟨K,B,U,hK,hpK,hcv,hsub,hB,hxB,hU,law⟩ :=
    localChartEvolution e D hD W hw p hpD (θ a,x) ⟨haR,hi⟩
  refine ⟨K,B,fun z => (U z).2,hK,hpK,hcv,hB,hxB,hU.snd,?_⟩
  filter_upwards [hθ.continuousAt.eventually (hR.eventually_mem haR)] with q hq
  intro c hc s hs hcs hbs t ht
  let J := K ∩ timeInterval
  let d := fun r : ℝ => (θ q,c r)
  have hJ : Convex ℝ J := hcv.inter timeConvex
  have hd : ContinuousOn d J :=
    continuousOn_const.prodMk ((liftCont hc).mono inter_subset_right)
  have ode : ∀ r ∈ J, d r ∈ e.source →
      HasDerivWithinAt (fun u => e (d u)) (W (r,e (d r))) J r := by
    intro r hr hsrc
    have hdG : DifferentiableAt ℝ G (r,θ q) :=
      (hG.contDiffAt ((hD.prod hR).mem_nhds ⟨hsub hr.1,hq⟩)).differentiableAt (by simp)
    have he : speed n (g q) i.1 r = V (r,θ q) :=
      (localTimeD hD ⟨hsub hr.1,hr.2⟩ (timeD hdG) (agree q hq)).derivWithin
        (timeUnique hr.2)
    have hz : HasDerivWithinAt (fun _ : ℝ => θ q) 0 J r := by
      apply HasDerivAt.hasDerivWithinAt
      apply hasDerivAt_const
    change HasDerivWithinAt (fun u => (θ q,P.chart i (c u)))
      (0,field A i (V (r,θ q)) (P.chart i (c r))) J r
    rw [← he]
    exact hz.prodMk ((liftODE hc r hr.2 i hsrc.2).mono inter_subset_right)
  have hds : d s ∈ e.source := ⟨hq,hcs⟩
  have hdb : e (d s) ∈ B := hbs
  have res : d t ∈ e.source ∧ e (d t) = U (s,t,e (d s)) := by
    first
    | exact law J hJ inter_subset_left d hd ode s hs hds hdb t ht
    | exact law J hJ inter_subset_left d hd ode s hs t ht hds hdb
  exact ⟨res.1.2,congrArg Prod.snd res.2⟩

/-- Two-sided local continuation on the connected time interval. -/
theorem smoothLift {θ : Q → Coord n} {g : Q → ℝ → S} {a : Q}
    (hθ : ContDiffAt ℝ ∞ θ a) (hg : Family n θ g a)
    (c : Q → ℝ → X) (hc : ∀ q, Lifts A (g q) (c q))
    (start : Plot P (fun q => c q 0) a) :
    ∀ t ∈ timeInterval, Plot P (fun q => c q t) a := by
  let Good (r : ℝ) := Plot P (fun q => c q r) a
  refine propagateOnInterval timeConvex.isPreconnected Good ?_ timeZero start
  intro p hp
  obtain ⟨i,hi⟩ := P.covers (c a p)
  obtain ⟨K,B,U,hK,hpK,_,hB,hxB,hU,law⟩ :=
    localTube A hθ hg p hp _ (liftBase (hc a) p hp) i hi
  let Ready (r : ℝ) := r ∈ K ∩ timeInterval ∧ c a r ∈ (P.chart i).source ∧
    (θ a,P.chart i (c a r)) ∈ B
  have rp : Ready p := ⟨⟨hpK,hp⟩,hi,hxB⟩
  have cp : Tendsto (c a) (𝓝[timeInterval] p) (𝓝 (c a p)) := liftCont (hc a) p hp
  have zp : Tendsto (fun r => (θ a,P.chart i (c a r))) (𝓝[timeInterval] p)
      (𝓝 (θ a,P.chart i (c a p))) :=
    tendsto_const_nhds.prodMk_nhds (((P.chart i).continuousAt hi).tendsto.comp cp)
  have near : ∀ᶠ r in 𝓝[timeInterval] p, Ready r := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.mem_nhds hpK),
      self_mem_nhdsWithin,cp.eventually ((P.chart i).open_source.eventually_mem hi),
      zp.eventually (hB.eventually_mem hxB)] with r hr ht hs hb
    exact ⟨⟨hr,ht⟩,hs,hb⟩
  have step (r : ℝ) (hr : Ready r) (t : ℝ) (ht : Ready t) (gr : Good r) : Good t := by
    have dz : ContDiffAt ℝ ∞ (fun q => (θ q,P.chart i (c q r))) a :=
      hθ.prodMk (gr.2 i hr.2.1)
    have eq : ∀ᶠ q in 𝓝 a, c q t ∈ (P.chart i).source ∧
        P.chart i (c q t) = U (r,t,θ q,P.chart i (c q r)) := by
      filter_upwards [law,gr.1.eventually ((P.chart i).open_source.eventually_mem hr.2.1),
        dz.continuousAt.eventually (hB.eventually_mem hr.2.2)] with q hq hs hb
      exact hq (c q) (hc q) r hr.1 hs hb t ht.1
    have du : ContDiffAt ℝ ∞ U (r,t,θ a,P.chart i (c a r)) :=
      hU.contDiffAt ((hK.prod (hK.prod hB)).mem_nhds ⟨hr.1.1,ht.1.1,hr.2.2⟩)
    refine plotOfChart (P := P) (i := i) (eq.mono fun _ h => h.1) ?_
    have inner : ContDiffAt ℝ ∞ (fun q => (r,t,θ q,P.chart i (c q r))) a :=
      contDiff_const.contDiffAt.prodMk (contDiff_const.contDiffAt.prodMk dz)
    exact (du.comp a inner).congr_of_eventuallyEq (eq.mono fun _ h => h.2)
  filter_upwards [near] with r hr
  exact ⟨step p rp r hr,step r hr p rp⟩

lemma uniqueLift {g : ℝ → S} (hg : SmoothBundlePath n g) {c d : ℝ → X}
    (hc : Lifts A g c) (hd : Lifts A g d) (h0 : c 0 = d 0) :
    ∀ r ∈ timeInterval, c r = d r := by
  refine propagateOnInterval timeConvex.isPreconnected (fun r => c r = d r) ?_ timeZero h0
  intro p hp
  by_cases he : c p = d p
  · obtain ⟨i,hi⟩ := P.covers (c p)
    obtain ⟨K,B,U,hK,hpK,_,_,hb,_,law⟩ := localTube A
      (θ := fun _ : ℝ => 0) contDiff_const.contDiffAt (fixedFamily hg (0 : ℝ))
      p hp _ (liftBase hc p hp) i hi
    have hi' : d p ∈ (P.chart i).source := by rw [← he]; exact hi
    have hb' : ((0 : Coord n),P.chart i (d p)) ∈ B := by rw [← he]; exact hb
    have h := law.self_of_nhds
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.mem_nhds hpK),
      self_mem_nhdsWithin] with r hr ht
    have a := h c hc p ⟨hpK,hp⟩ hi hb r ⟨hr,ht⟩
    have b := h d hd p ⟨hpK,hp⟩ hi' hb' r ⟨hr,ht⟩
    refine iff_of_true he ((P.chart i).injOn a.1 b.1 ?_)
    rw [a.2,b.2,he]
  · obtain ⟨u,v,hu,hv,hm,hn,hdis⟩ := t2_separation he
    have cp : Tendsto c (𝓝[timeInterval] p) (𝓝 (c p)) := liftCont hc p hp
    have dp : Tendsto d (𝓝[timeInterval] p) (𝓝 (d p)) := liftCont hd p hp
    filter_upwards [cp.eventually (hu.eventually_mem hm),
      dp.eventually (hv.eventually_mem hn)] with r hr hs
    exact iff_of_false he (fun e => Set.disjoint_left.mp hdis hr (e.symm ▸ hs))

/-- A common spacetime extension of the coordinate trajectories near one
time. Its mixed derivatives will compute the transported tangent vectors. -/
lemma jointExtension {g : ℝ → S} (hg : SmoothBundlePath n g)
    (c : Q → ℝ → X) (hc : ∀ q, Lifts A g (c q)) (a : Q)
    (p : ℝ) (hp : p ∈ timeInterval) (i : S × Y) (hi : c a p ∈ (P.chart i).source)
    (hs : ∀ᶠ q in 𝓝 a, Plot P (fun y => c y p) q) :
    ∃ (K : Set ℝ) (G : ℝ × Q → TotalModel n m), IsOpen K ∧ p ∈ K ∧ Convex ℝ K ∧
      ∀ᶠ q in 𝓝 a, ∀ r ∈ K ∩ timeInterval, c q r ∈ (P.chart i).source ∧
        P.chart i (c q r) = G (r,q) ∧ ContDiffAt ℝ ∞ G (r,q) := by
  obtain ⟨K,B,U,hK,hpK,hcv,hB,hb,hU,law⟩ := localTube A
    (θ := fun _ : Q => 0) contDiff_const.contDiffAt (fixedFamily hg a)
    p hp _ (liftBase (hc a) p hp) i hi
  let z := fun q => P.chart i (c q p)
  let G := fun w : ℝ × Q => U (p,w.1,0,z w.2)
  have dz : ContDiffAt ℝ ∞ (fun q => ((0 : Coord n),z q)) a :=
    contDiff_const.contDiffAt.prodMk (hs.self_of_nhds.2 i hi)
  refine ⟨K,G,hK,hpK,hcv,?_⟩
  filter_upwards [law,hs,hs.self_of_nhds.1.eventually
    ((P.chart i).open_source.eventually_mem hi),dz.continuousAt.eventually
    (hB.eventually_mem hb)] with q hq sq mq bq
  intro r hr
  have eq := hq (c q) (hc q) p ⟨hpK,hp⟩ mq bq r hr
  refine ⟨eq.1,eq.2,?_⟩
  have du : ContDiffAt ℝ ∞ U (p,r,0,z q) :=
    hU.contDiffAt ((hK.prod (hK.prod hB)).mem_nhds ⟨hpK,hr.1,bq⟩)
  have dsecond : ContDiffAt ℝ ∞ (Prod.snd : ℝ × Q → Q) (r,q) :=
    contDiff_snd.contDiffAt
  have dzq := (sq.2 i mq).comp (r,q) dsecond
  have inner : ContDiffAt ℝ ∞ (fun w : ℝ × Q => (p,w.1,(0 : Coord n),z w.2)) (r,q) :=
    contDiff_const.contDiffAt.prodMk (contDiff_fst.contDiffAt.prodMk
      (contDiff_const.contDiffAt.prodMk dzq))
  exact du.comp (r,q) inner

end ComplexFiberBundle.Geometry.KahlerFibrations.RadialTransport
end
