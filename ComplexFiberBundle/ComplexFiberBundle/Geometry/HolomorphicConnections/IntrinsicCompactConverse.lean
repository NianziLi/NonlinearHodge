import ComplexFiberBundle.Geometry.HolomorphicConnections.ProjectionLevelMaps
import ComplexFiberBundle.Geometry.HolomorphicConnections.IntrinsicPair

noncomputable section

open Filter Set
open scoped Classical Topology Manifold ContDiff
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport
open ComplexFiberBundle.Geometry.ParallelTransport.Intrinsic
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open NonlinearHodge.PaperGeometry MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.ProductCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u
variable {n m : ℕ}

variable {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S}
variable {P : ComplexBundle n m Y f}


/-- The holomorphic submersion atlas, written over holomorphic base balls.
A chart above a given base ball need only cover one point of X.
The final clause expresses that the vertical complex structure induced by
the holomorphic atlas is the one on the given smooth complex bundle. -/
structure ProjectionAtlas (P : ComplexBundle n m Y f) where
  ball : S → LocalRadial.CoordinateBall n S
  mem : ∀ s, s ∈ (ball s).chart.source
  C : S → X → OpenPartialHomeomorph X (TotalModel n m)
  covers : ∀ s x, f x ∈ (ball s).chart.source → x ∈ (C s x).source
  lies : ∀ s i x, x ∈ (C s i).source → f x ∈ (ball s).chart.source
  projects : ∀ s i x, x ∈ (C s i).source → (C s i x).1 = (ball s).chart (f x)
  regular : ∀ s t i j x, x ∈ (C s i).source → x ∈ (C t j).source →
    DifferentiableAt ℂ (fun p => (C t j ((C s i).symm p)).2) (C s i x)
  smooth : ∀ s i x, x ∈ (C s i).source →
    ContDiffAt ℝ ∞ (fun z => C s i ((chartAt (TotalModel n m) x).symm z))
      (chartAt (TotalModel n m) x x) ∧
    ContDiffAt ℝ ∞ (fun z => chartAt (TotalModel n m) x ((C s i).symm z)) (C s i x)
  vertical : ∀ s i a (p : FiberAt f a), p.val ∈ (C s i).source →
    ∀ k, p.val ∈ (P.chart k).source → ∀ v,
    fderiv ℝ (levelMap (C s i) ((ball s).chart a) p (P.chart k) id)
      (C s i p.val).2 (Complex.I • v) =
      P.J k (P.chart k p.val)
        (fderiv ℝ (levelMap (C s i) ((ball s).chart a) p (P.chart k) id) (C s i p.val).2 v)

namespace ProjectionAtlas

variable (D : ProjectionAtlas P)

lemma atLevel (s i) {a : S} (p : FiberAt f a) (hp : p.val ∈ (D.C s i).source) :
    SmoothLevelAt (D.C s i) ((D.ball s).chart a) p := by
  refine ⟨hp,?_,D.smooth s i p.val hp⟩
  have ha : a ∈ (D.ball s).chart.source := p.property ▸ D.lies s i p.val hp
  intro x hx
  rw [D.projects s i x hx]
  exact ⟨fun e => congrArg _ e,fun e => (D.ball s).chart.injOn (D.lies s i x hx) ha e⟩

lemma center {b : S} (a : FiberAt f b) : a.val ∈ (D.C b a.val).source :=
  D.covers _ _ (by rw [a.property]; exact D.mem _)

abbrev fiberSpace (b : S) : ChartedSpace (Coord m) (FiberAt f b) :=
  levelSpace (fun a : FiberAt f b => D.C b a.val) (fun _ => (D.ball b).chart b)
    D.center (fun a => (D.atLevel b _ a (D.center a)).2.1)

lemma fiberRegular (b : S) :
    letI := D.fiberSpace b
    ComplexAtlas (Coord m) (FiberAt f b) :=
  levelSpaceComplex (fun a : FiberAt f b => D.C b a.val) (fun _ => (D.ball b).chart b)
    D.center (fun a => (D.atLevel b _ a (D.center a)).2.1)
    (fun i j => D.regular b b i.val j.val)

lemma pointChart (P : ComplexBundle n m Y f) (x : X) : ∃ i, x ∈ (P.chart i).source := by
  refine ⟨(f x,(P.triv (f x) x).2), (P.chart_source _ _).mpr ?_⟩
  exact ⟨P.mem_patch _,mem_chart_source _ _⟩

lemma holMap (s t i j) {a b : S} (F : FiberAt f a → FiberAt f b)
    (hf : FiberHolomorphic P F) (p : FiberAt f a)
    (hp : p.val ∈ (D.C s i).source) (hq : (F p).val ∈ (D.C t j).source) :
    DifferentiableAt ℂ (levelMap (D.C s i) ((D.ball s).chart a) p (D.C t j) F)
      (D.C s i p.val).2 := by
  obtain ⟨k,hk⟩ := pointChart P p.val
  obtain ⟨l,hl⟩ := pointChart P (F p).val
  exact levelMapHolomorphic P hf p _ _ _ _ (D.atLevel s i p hp) (D.atLevel t j _ hq)
    k l hk hl (D.vertical s i a p hp k hk) (D.vertical t j b (F p) hq l hl)

variable {b : S} {T : OpenPartialHomeomorph (Coord n × FiberAt f b) X}

lemma nearCenter {c : OpenPartialHomeomorph X (TotalModel n m)} {r : Coord n}
    {p : FiberAt f b} (hc : SmoothLevelAt c r p) (a : FiberAt f b) :
    ∀ᶠ w in 𝓝 (c p.val).2, levelPoint c r a w = levelPoint c r p w := by
  have pair : (r,(c p.val).2) = c p.val :=
    Prod.ext ((hc.2.1 p.val hc.1).mp p.property).symm rfl
  have ht : (r,(c p.val).2) ∈ c.target := by rw [pair]; exact c.map_source hc.1
  have sl : ContinuousAt (fun w : Coord m => (r,w)) (c p.val).2 :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [sl.tendsto.eventually (c.open_target.eventually_mem ht)] with w hw
  exact Subtype.ext ((levelPoint_val c r a hc.2.1 hw).trans
    (levelPoint_val c r p hc.2.1 hw).symm)

lemma forwardSmooth {s : S} {i : X} (sm : AmbientSmooth m T)
    (a : FiberAt f b) (p : Coord n × FiberAt f b)
    (hp : p ∈ T.source) (hc : p.2.val ∈ (D.C b a.val).source)
    (hd : T p ∈ (D.C s i).source) :
    letI := D.fiberSpace b
    ContDiffAt ℝ ∞ (forward T (D.C s i) a) (p.1,chartAt (Coord m) a p.2) := by
  letI := D.fiberSpace b
  let c := D.C b a.val
  let d := D.C s i
  let r := (D.ball b).chart b
  let A := chartAt (TotalModel n m) p.2.val
  let K := chartAt (TotalModel n m) (T p)
  let q := (p.1,(c p.2.val).2)
  have h := D.atLevel b a.val p.2 hc
  obtain ⟨H,hH,he⟩ := sm.1 p hp
  have hv : H (p.1,A p.2.val) = K (T p) := he.self_of_nhds.symm
  have pair : (r,(c p.2.val).2) = c p.2.val :=
    Prod.ext ((h.2.1 _ hc).mp p.2.property).symm rfl
  have sl : ContDiffAt ℝ ∞ (fun w : TotalModel n m => (r,w.2)) q :=
    contDiffAt_const.prodMk contDiffAt_snd
  let J := fun w : TotalModel n m => (w.1,A (c.symm (r,w.2)))
  have dj : ContDiffAt ℝ ∞ J q := by
    refine contDiffAt_fst.prodMk (ContDiffAt.comp q (g := fun z => A (c.symm z)) ?_ sl)
    change ContDiffAt ℝ ∞ _ (r,(c p.2.val).2)
    rw [pair]
    exact h.2.2.2
  have jv : J q = (p.1,A p.2.val) := by
    dsimp only [J,q]
    rw [pair,c.left_inv hc]
  have hh : ContDiffAt ℝ ∞ H (J q) := by rw [jv]; exact hH
  have idd : ContDiffAt ℝ ∞ (fun z => d (K.symm z)) (H (J q)) := by
    rw [jv,hv]
    exact (D.smooth s i _ hd).1
  let R := fun w : TotalModel n m => (w.1,levelPoint c r a w.2)
  have lim : Tendsto R (𝓝 q) (𝓝 p) := by
    have l := (levelPoint_limit h).congr' ((nearCenter h a).mono (fun _ e => e.symm))
    exact continuousAt_fst.tendsto.prodMk_nhds (l.comp continuousAt_snd.tendsto)
  have ht : (r,(c p.2.val).2) ∈ c.target := by rw [pair]; exact c.map_source hc
  have kl := (T.continuousAt hp).tendsto.comp lim
  apply (idd.comp q (hh.comp q dj)).snd.congr_of_eventuallyEq
  filter_upwards [lim.eventually he,sl.continuousAt.tendsto.eventually
    (c.open_target.eventually_mem ht),kl.eventually
      (K.open_source.eventually_mem (mem_chart_source _ _))] with w hw ht' hk
  change (d (T (R w))).2 = (d (K.symm (H (w.1,A (c.symm (r,w.2)))))).2
  change K (T (R w)) = H (w.1,A (levelPoint c r a w.2).val) at hw
  rw [levelPoint_val c r a h.2.1 ht'] at hw
  change T (R w) ∈ K.source at hk
  rw [← hw,K.left_inv hk]

/-- A fixed compact fiber works as a common model over every coordinate ball. -/
def ModelProduct (P : ComplexBundle n m Y f) (b : S) (B : LocalRadial.CoordinateBall n S)
    (T : OpenPartialHomeomorph (Coord n × FiberAt f b) X) : Prop :=
  T.source = B.chart.target ×ˢ (univ : Set (FiberAt f b)) ∧
  T.target = f ⁻¹' B.chart.source ∧
  (∀ p ∈ T.source, f (T p) = B.chart.symm p.1) ∧
  AmbientSmooth m T ∧
  ∀ s : B.chart.source, ∃ F : FiberAt f b ≃ FiberAt f s.val,
    FiberHolomorphic P F.toFun ∧ FiberHolomorphic P F.invFun ∧
    (∀ y, T (B.chart s.val,y) = (F y).val) ∧
    ∀ x : FiberAt f s.val, (T.symm x.val).2 = F.symm x

lemma compatible {s : S} (h : ModelProduct P b (D.ball s) T) :
    letI := D.fiberSpace b
    Compatible T (D.C s) := by
  letI := D.fiberSpace b
  obtain ⟨ts,tt,hb,sm,hs⟩ := h
  let β := (D.ball s).chart
  have mem (p) (hp : p ∈ T.source) : p.1 ∈ β.target := by rw [ts] at hp; exact hp.1
  refine ⟨?_,D.regular s s,?_⟩
  · intro i p hp hi
    rw [D.projects s i _ hi,hb p hp,β.right_inv (mem p hp)]
  intro i a p hp ha hi
  have hc : p.2.val ∈ (D.C b a.val).source := ha
  refine ⟨D.forwardSmooth sm a p hp hc hi,?_⟩
  let x : β.source := ⟨β.symm p.1,β.map_target (mem p hp)⟩
  have hx : β x.val = p.1 := β.right_inv (mem p hp)
  obtain ⟨F,ff,fi,ef,ei⟩ := hs x
  have tf (y) : T (p.1,y) = (F y).val := by rw [← hx]; exact ef y
  have tid : T p = (F p.2).val := tf p.2
  have hd : (F p.2).val ∈ (D.C s i).source := tid ▸ hi
  constructor
  · have hf := D.holMap b s a.val i F.toFun ff p.2 hc hd
    apply hf.congr_of_eventuallyEq
    filter_upwards [nearCenter (D.atLevel b a.val p.2 hc) a] with w hw
    change (D.C s i (T (p.1,levelPoint (D.C b a.val) ((D.ball b).chart b) a w))).2 =
      (D.C s i (F (levelPoint (D.C b a.val) ((D.ball b).chart b) p.2 w)).val).2
    rw [tf,hw]
  · have hh : (F.symm (F p.2)).val ∈ (D.C b a.val).source := by
      rw [F.symm_apply_apply]; exact hc
    have hf := D.holMap s b i a.val F.invFun fi (F p.2) hd hh
    let d := D.C s i
    have pair : (β x.val,(d (F p.2).val).2) = d (F p.2).val :=
      Prod.ext (((D.atLevel _ _ _ hd).2.1 _ hd).mp (F p.2).property).symm rfl
    have ht : (β x.val,(d (F p.2).val).2) ∈ d.target := by rw [pair]; exact d.map_source hd
    have sl : ContinuousAt (fun w : Coord m => (β x.val,w)) (d (F p.2).val).2 :=
      continuousAt_const.prodMk continuousAt_id
    rw [tid]
    apply hf.congr_of_eventuallyEq
    filter_upwards [sl.tendsto.eventually (d.open_target.eventually_mem ht)] with w hw
    let y := levelPoint d (β x.val) (F p.2) w
    have hy : y.val = d.symm (p.1,w) := by
      rw [← hx]
      exact levelPoint_val d _ _ (D.atLevel _ _ _ hd).2.1 hw
    change (D.C b a.val (T.symm (d.symm (p.1,w))).2.val).2 = (D.C b a.val (F.symm y).val).2
    rw [←hy,ei]

/-- Local holomorphic products with a single compact reference fiber.
Both coordinates of each direction are checked in the original atlas. -/
def IsHolomorphicBundle (D : ProjectionAtlas P) (b : S) : Prop :=
  letI := D.fiberSpace b
  ComplexAtlas (Coord m) (FiberAt f b) ∧
  ∀ s : S, ∃ (U : Set S) (e : OpenPartialHomeomorph (S × FiberAt f b) X),
    IsOpen U ∧ s ∈ U ∧ U ⊆ (D.ball s).chart.source ∧
    e.source = U ×ˢ (univ : Set (FiberAt f b)) ∧ e.target = f ⁻¹' U ∧
    (∀ p ∈ e.source, f (e p) = p.1) ∧
    (∀ x ∈ e.target, (e.symm x).1 = f x) ∧
    ∀ r ∈ U, ∀ a : FiberAt f b, (∃ i, e (r,a) ∈ (D.C s i).source) ∧
      ∀ i, e (r,a) ∈ (D.C s i).source →
        (D.C s i (e (r,a))).1 = (D.ball s).chart r ∧
        DifferentiableAt ℂ (fun p : TotalModel n m =>
          D.C s i (e ((D.ball s).chart.symm p.1,(chartAt (Coord m) a).symm p.2)))
            ((D.ball s).chart r,origin (Coord m) a) ∧
        DifferentiableAt ℂ (fun p : TotalModel n m =>
          ((D.ball s).chart (e.symm ((D.C s i).symm p)).1,
            chartAt (Coord m) a (e.symm ((D.C s i).symm p)).2)) (D.C s i (e (r,a)))

/-- Isotriviality means actual smooth products around each base point whose
restrictions are biholomorphisms from one and the same complex fiber. -/
def Isotrivial (P : ComplexBundle n m Y f) (b : S) : Prop :=
  ∀ s : S, ∃ (B : LocalRadial.CoordinateBall n S)
    (T : OpenPartialHomeomorph (Coord n × FiberAt f b) X),
    s ∈ B.chart.source ∧ ModelProduct P b B T

theorem compactConverse [ConnectedSpace S]
    (compact : ∀ s : S, IsCompact (f ⁻¹' {s}))
    (A B : OneZeroConnection P) (ha : Lifting A (-j0 n)) (hb : Lifting B (j0 n))
    (b : S) :
    Isotrivial P b ∧ ∀ D : ProjectionAtlas P, IsHolomorphicBundle D b := by
  obtain ⟨neg,pos⟩ := IntrinsicPair.combineIndependentLifts A B ha hb
  have get (C : LocalRadial.CoordinateBall n S) :
      ∃ T, ModelProduct P b C T :=
    radialAmbientProducts P compact _ neg pos b C
  constructor
  · intro s
    obtain ⟨C,hc⟩ := LocalRadial.centeredBall (n := n) s
    obtain ⟨T,ht⟩ := get C
    exact ⟨C,T,hc,ht⟩
  intro D
  letI : CompactSpace (FiberAt f b) := isCompact_iff_compactSpace.mp (compact b)
  letI := D.fiberSpace b
  refine ⟨D.fiberRegular b,?_⟩
  intro s
  obtain ⟨T,ht⟩ := get (D.ball s)
  have cover (p) (hp : p ∈ T.source) : ∃ i, T p ∈ (D.C s i).source := by
    have hm := T.map_source hp
    rw [ht.2.1] at hm
    exact ⟨T p,D.covers _ _ hm⟩
  exact holomorphicProductOverBase (D.fiberRegular b) (D.compatible ht)
    (D.ball s).chart f ht.1 ht.2.1 ht.2.2.1 cover s (D.mem s)

end ProjectionAtlas
end ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.ProductCharts
end
