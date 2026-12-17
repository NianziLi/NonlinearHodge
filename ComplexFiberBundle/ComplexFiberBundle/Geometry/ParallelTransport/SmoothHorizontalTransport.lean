import ComplexFiberBundle.Geometry.ParallelTransport.HorizontalLiftThroughAnyTime
import ComplexFiberBundle.Geometry.ParallelTransport.ChartEvolution
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
Li–Sheng, Connections, metrics and Higgs fields on complex fiber bundles,
arXiv:2602.13838v3, §3.2, proof of Lemma 3.15 (lem:hol_parallel_transport).

This is the smooth-dependence and reversal step preceding the variation
of the antiholomorphic initial derivative. The given path is smooth by
local smooth extension in real base coordinates, including at the two
endpoints. We derive the one-sided derivative convention of the existing
horizontal-lift theorem from these extensions.

The paper's definition of a complex fiber bundle and the paragraph
immediately preceding it describe a smooth fiber bundle with a smooth
vertical endomorphism J whose square is minus the identity and whose
relative Nijenhuis tensor vanishes. The imported ComplexBundle uses this
description. The typical fiber Y has a real smooth atlas. Its coordinate
model Coord m is used over ℝ, and the vertical endomorphism can vary with
the base and fiber point. The trivializations need not identify the
complex structures of distinct fibers.

The coordinate lemmas below identify the real overlap differentials and
the relative Nijenhuis expression in these conventions. Completeness
requires existence of individual horizontal curves from time zero.
Dependence on the initial point and the inverse laws are proved below.

The fibers are the actual level sets of the bundle projection. Smoothness
on a fiber is expressed by local smooth extensions in the ambient real
charts. In adapted product coordinates a level set is exactly a slice
with fixed first coordinate, as proved below. For families the time
coordinate is retained in the extension, also at the endpoints.
-/

open TopologicalSpace Set Filter
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval velocity SmoothInChart)

namespace ComplexFiberBundle.Geometry.ParallelTransport

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u

abbrev TransportTime := {r : ℝ // r ∈ timeInterval}

abbrev FiberAt {X S : Type u} (f : X → S) (s : S) := {x : X // f x = s}

/-- The overlap operator used in ComplexBundle.change_J and
OneZeroConnection.compatible is the real Fréchet derivative of the
coordinate change at the source coordinate of the point. -/
theorem transitionD_eq_realDerivative {Z : Type u} [TopologicalSpace Z]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e d : OpenPartialHomeomorph Z E) (x : Z) :
    transitionD e d x = fderiv ℝ (fun z => d (e.symm z)) (e x) := rfl

/-- Smooth paths on the closed interval, tested by local real smooth
extensions in every base chart containing the value. -/
def SmoothBundlePath (n : ℕ) {S : Type u} [TopologicalSpace S]
    [ChartedSpace (Coord n) S] (γ : ℝ → S) : Prop :=
  ContinuousOn γ timeInterval ∧
  ∀ s : S, ∀ t ∈ timeInterval, γ t ∈ (chartAt (Coord n) s).source →
    ∃ (D : Set ℝ) (σ : ℝ → Coord n), IsOpen D ∧ t ∈ D ∧
      ContDiffOn ℝ ∞ σ D ∧
      EqOn (fun r => chartAt (Coord n) s (γ r)) σ (D ∩ timeInterval)

/-- The library's iterated velocity test is ordinary differentiability
of every iterated real derivative within the closed interval. -/
theorem smoothInChart_iff_timeDerivatives {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : ℝ → E) (t : ℝ) :
    SmoothInChart p t ↔ ∀ j : ℕ, DifferentiableWithinAt ℝ
      (iteratedDerivWithin j p timeInterval) timeInterval t := by
  have e (j : ℕ) : velocity^[j] p = iteratedDerivWithin j p timeInterval :=
    funext fun x => (iteratedDerivWithin_eq_iterate (x := x)).symm
  constructor
  · intro h j
    rw [← e j]
    exact h j
  · intro h j
    rw [e j]
    exact h j

/-- Explicit one-sided smoothness test for the paths quantified over
by completeness. Each derivative is taken within the original interval. -/
theorem smoothBase_iff_chartDerivatives (n : ℕ) {S : Type u}
    [TopologicalSpace S] [ChartedSpace (Coord n) S] (γ : ℝ → S) :
    SmoothBase n γ ↔ ContinuousOn γ timeInterval ∧
      ∀ s : S, ∀ t ∈ timeInterval, γ t ∈ (chartAt (Coord n) s).source →
        ∀ j : ℕ, DifferentiableWithinAt ℝ
          (iteratedDerivWithin j (fun r => chartAt (Coord n) s (γ r)) timeInterval)
          timeInterval t := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro s t ht hs
    exact (smoothInChart_iff_timeDerivatives
      (fun r => chartAt (Coord n) s (γ r)) t).mp (h.2 s t ht hs)
  · intro h
    refine ⟨h.1,?_⟩
    intro s t ht hs
    exact (smoothInChart_iff_timeDerivatives
      (fun r => chartAt (Coord n) s (γ r)) t).mpr (h.2 s t ht hs)

private theorem smoothWithinChart {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ → E} {t : ℝ} (ht : t ∈ timeInterval)
    (h : ContDiffWithinAt ℝ ∞ p timeInterval t) : SmoothInChart p t := by
  apply (smoothInChart_iff_timeDerivatives p t).mpr
  intro n
  have u : UniqueDiffOn ℝ (insert t timeInterval) := by
    rw [insert_eq_of_mem ht]
    exact uniqueDiffOn_Icc zero_lt_one
  exact h.differentiableWithinAt_iteratedDerivWithin
    (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top n)) u

private theorem agreeNear {E : Type*} {p σ : ℝ → E} {D : Set ℝ} {t : ℝ}
    (hD : IsOpen D) (ht : t ∈ D) (he : EqOn p σ (D ∩ timeInterval)) :
    p =ᶠ[𝓝[timeInterval] t] σ := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hD.mem_nhds ht),
    self_mem_nhdsWithin] with r hr hrI
  exact he ⟨hr,hrI⟩

/-- The extension convention supplies all the iterated within derivatives
used by completeness and uniqueness in the bundle library. -/
theorem SmoothBundlePath.smoothBase {n : ℕ} {S : Type u} [TopologicalSpace S]
    [ChartedSpace (Coord n) S] {γ : ℝ → S} (hg : SmoothBundlePath n γ) :
    SmoothBase n γ := by
  refine ⟨hg.1,?_⟩
  intro s t ht hs
  obtain ⟨D,σ,hD,htD,hσ,he⟩ := hg.2 s t ht hs
  have h : ContDiffWithinAt ℝ ∞ σ timeInterval t :=
    (hσ.contDiffAt (hD.mem_nhds htD)).contDiffWithinAt
  exact smoothWithinChart ht
    (h.congr_of_eventuallyEq (agreeNear hD htD he) (he ⟨htD,ht⟩))

private theorem velocityOfExtension {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p σ : ℝ → E} {D : Set ℝ} {t : ℝ}
    (ht : t ∈ timeInterval) (hD : IsOpen D) (htD : t ∈ D)
    (hσ : ContDiffOn ℝ ∞ σ D) (he : EqOn p σ (D ∩ timeInterval)) :
    velocity p t = deriv σ t := by
  have hd : DifferentiableAt ℝ σ t :=
    (hσ.contDiffAt (hD.mem_nhds htD)).differentiableAt (by simp)
  have h : HasDerivWithinAt σ (deriv σ t) timeInterval t :=
    hd.hasDerivAt.hasDerivWithinAt
  have h' : HasDerivWithinAt p (deriv σ t) timeInterval t :=
    h.congr_of_eventuallyEq (agreeNear hD htD he) (he ⟨htD,ht⟩)
  have hu : UniqueDiffOn ℝ timeInterval := uniqueDiffOn_Icc zero_lt_one
  exact h'.derivWithin (hu t ht)

/-- A smooth coordinate extension of the germ of `g` at `x`. The source
coordinates `k` may be restricted to a fiber or a product with closed time.
The eventual source membership permits application of the inverse chart. -/
def ChartSmoothAt {Z X : Type u} [TopologicalSpace Z] [TopologicalSpace X]
    {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Z → D) (x : Z) (g : Z → X) (e : OpenPartialHomeomorph X E) : Prop :=
  ∃ G : D → E, ContDiffAt ℝ ∞ G (k x) ∧
    ∀ᶠ y in 𝓝 x, g y ∈ e.source ∧ e (g y) = G (k y)

/-- Smoothness of a map on the actual fibers, in real manifold charts. -/
def SmoothFiberMap (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X S : Type u} [TopologicalSpace X] [ChartedSpace E X]
    {f : X → S} {s t : S} (g : FiberAt f s → FiberAt f t) : Prop :=
  ∀ x : FiberAt f s, ChartSmoothAt
    (fun y : FiberAt f s => chartAt E x.val y.val) x
    (fun y => (g y).val) (chartAt E (g x).val)

/-- Joint smoothness in time and the initial fiber variable. The extension
is a function on the full real product model at each point. -/
def SmoothFiberFamily (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X S : Type u} [TopologicalSpace X] [ChartedSpace E X]
    {f : X → S} {s : S} (g : TransportTime × FiberAt f s → X) : Prop :=
  ∀ (t : TransportTime) (x : FiberAt f s), ChartSmoothAt
    (fun p : TransportTime × FiberAt f s => (p.1.val,chartAt E x.val p.2.val))
    (t,x) g (chartAt E (g (t,x)))

section Coordinates

variable {Z X : Type u} [TopologicalSpace Z] [TopologicalSpace X]
  {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem changeOutput {k : Z → D} {x : Z} {g : Z → X}
    {e d : OpenPartialHomeomorph X E} (hk : ContinuousAt k x)
    (hg : ChartSmoothAt k x g e) (hd : g x ∈ d.source)
    (hchange : ContDiffAt ℝ ∞ (fun v => d (e.symm v)) (e (g x))) :
    ChartSmoothAt k x g d := by
  obtain ⟨G,hG,heq⟩ := hg
  obtain ⟨hs,he⟩ := heq.self_of_nhds
  have ht : G (k x) ∈ e.target := by
    rw [← he]
    exact e.map_source hs
  have hd' : e.symm (G (k x)) ∈ d.source := by
    rw [← he,e.left_inv hs]
    exact hd
  have hc : ContinuousAt (fun y => e.symm (G (k y))) x :=
    ((e.symm.continuousAt ht).comp hG.continuousAt).comp hk
  have near : ∀ᶠ y in 𝓝 x, e.symm (G (k y)) ∈ d.source :=
    hc.preimage_mem_nhds (d.open_source.mem_nhds hd')
  rw [he] at hchange
  refine ⟨fun v => d (e.symm (G v)),hchange.comp (k x) hG,?_⟩
  filter_upwards [heq,near] with y hy hy'
  rw [← hy.2,e.left_inv hy.1] at hy' ⊢
  exact ⟨hy',rfl⟩

private theorem restrictTime {k : Z → E} {x : Z} {t : TransportTime}
    {g : TransportTime × Z → X} {e : OpenPartialHomeomorph X E}
    (h : ChartSmoothAt (fun p : TransportTime × Z => (p.1.val,k p.2))
      (t,x) g e) : ChartSmoothAt k x (fun y => g (t,y)) e := by
  obtain ⟨G,hG,heq⟩ := h
  have ins : ContDiff ℝ ∞ (fun v : E => (t.val,v)) :=
    contDiff_const.prodMk contDiff_id
  have hc : Continuous (fun y : Z => (t,y)) := continuous_const.prodMk continuous_id
  have hi : Tendsto (fun y : Z => (t,y)) (𝓝 x) (𝓝 (t,x)) := hc.continuousAt
  exact ⟨fun v => G (t.val,v),hG.comp (k x) ins.contDiffAt,hi.eventually heq⟩

/-- Compose the initial-coordinate germ with a local evolution, shrinking
its neighborhood by continuity of the initial-coordinate extension. -/
private theorem smoothRestart {k : Z → E} {x : Z} (hk : ContinuousAt k x)
    (c : Z → ℝ → X) (e : OpenPartialHomeomorph X E)
    {I : Set ℝ} {B : Set E} {U : ℝ × ℝ × E → E}
    (hI : IsOpen I) (hB : IsOpen B) (hU : ContDiffOn ℝ ∞ U (I ×ˢ (I ×ˢ B)))
    {s : ℝ} (hs : s ∈ I) (hB0 : e (c x s) ∈ B)
    (t : TransportTime) (ht : t.val ∈ I)
    (h0 : ChartSmoothAt k x (fun y => c y s) e)
    (law : ∀ y : Z, c y s ∈ e.source → e (c y s) ∈ B →
      ∀ r : TransportTime, r.val ∈ I →
        c y r.val ∈ e.source ∧ e (c y r.val) = U (s,r.val,e (c y s))) :
    ChartSmoothAt (fun p : TransportTime × Z => (p.1.val,k p.2))
      (t,x) (fun p => c p.2 p.1.val) e := by
  obtain ⟨G,hG,heq⟩ := h0
  have hGb : G (k x) ∈ B := by
    rw [← heq.self_of_nhds.2]
    exact hB0
  have houter : ContDiffAt ℝ ∞ U (s,t.val,G (k x)) :=
    hU.contDiffAt ((hI.prod (hI.prod hB)).mem_nhds ⟨hs,ht,hGb⟩)
  have hg' : ContDiffAt ℝ ∞ (fun p : ℝ × E => G p.2) (t.val,k x) :=
    hG.comp (t.val,k x) contDiff_snd.contDiffAt
  have hinner : ContDiffAt ℝ ∞ (fun p : ℝ × E => (s,p.1,G p.2)) (t.val,k x) :=
    contDiff_const.contDiffAt.prodMk (contDiff_fst.contDiffAt.prodMk hg')
  refine ⟨fun p => U (s,p.1,G p.2),houter.comp (t.val,k x) hinner,?_⟩
  have near : ∀ᶠ y in 𝓝 x, G (k y) ∈ B :=
    (hG.continuousAt.comp hk).preimage_mem_nhds (hB.mem_nhds hGb)
  have htcont : Continuous (fun p : TransportTime × Z => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hfst : Tendsto (fun p : TransportTime × Z => p.1.val)
      (𝓝 (t,x)) (𝓝 t.val) := htcont.continuousAt
  have hsnd : Tendsto (Prod.snd : TransportTime × Z → Z)
      (𝓝 (t,x)) (𝓝 x) := continuous_snd.continuousAt
  filter_upwards [hfst.eventually (hI.eventually_mem ht),hsnd.eventually heq,
    hsnd.eventually near] with p hp hp0 hpB
  have hpb : e (c p.2 s) ∈ B := by
    rw [hp0.2]
    exact hpB
  change c p.2 p.1.val ∈ e.source ∧ e (c p.2 p.1.val) = U (s,p.1.val,G (k p.2))
  rw [← hp0.2]
  exact law p.2 hp0.1 hpb p.1 hp

end Coordinates

private noncomputable def restrictLiftMatrix (n m : ℕ) :
    LiftMatrix n m →L[ℝ] ((Coord n × Coord n) →L[ℝ] TotalModel n m) := by
  let L : LiftMatrix n m →ₗ[ℝ] ((Coord n × Coord n) →L[ℝ] TotalModel n m) :=
    { toFun := fun M => M.restrictScalars ℝ
      map_add' := by intro M N; rfl
      map_smul' := by intro r M; rfl }
  exact L.mkContinuous 1 (by
    intro M
    rw [one_mul]
    exact (M.restrictScalars ℝ).opNorm_le_bound (norm_nonneg M)
      (fun v => M.le_opNorm v))

section Bundle

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S}

/-- Adapted product charts identify the actual fiber with a fixed-base
slice of their target. The remaining coordinate is the real fiber
coordinate in the given smooth trivialization. -/
theorem fiber_iff_fixedBaseCoordinate (P : ComplexBundle n m Y f)
    (i : S × Y) {s : S} (hs : s ∈ P.patch i.1)
    (x : X) (hx : x ∈ (P.chart i).source) :
    f x = s ↔ (P.chart i x).1 = chartAt (Coord n) i.1 s := by
  let e := chartAt (Coord n) i.1
  have ha : f x ∈ e.source := P.patch_in i.1 ((P.chart_source i x).mp hx).1
  have hb : s ∈ e.source := P.patch_in i.1 hs
  rw [P.chart_eq i x hx]
  change f x = s ↔ e (f x) = e s
  constructor
  · intro h
    exact congrArg (fun u => e u) h
  · intro h
    exact (e.left_inv ha).symm.trans
      ((congrArg (fun z => e.symm z) h).trans (e.left_inv hb))

/-- On an overlap the imported transition operator is an actual derivative.
Factor the coordinate change through the real manifold chart at x. -/
theorem adaptedChangeHasDerivative (P : ComplexBundle n m Y f)
    (i j : S × Y) (x : X) (hi : x ∈ (P.chart i).source)
    (hj : x ∈ (P.chart j).source) :
    HasFDerivAt (fun z => P.chart j ((P.chart i).symm z))
      (transitionD (P.chart i) (P.chart j) x) (P.chart i x) := by
  let e := P.chart i
  let d := P.chart j
  let k := chartAt (TotalModel n m) x
  let innerMap : TotalModel n m → TotalModel n m := fun z => k (e.symm z)
  let outerMap : TotalModel n m → TotalModel n m := fun z => d (k.symm z)
  have h₁ : ContDiffAt ℝ ∞ innerMap (e x) :=
    (P.smooth_coordinates i x hi).2
  have h₂ : ContDiffAt ℝ ∞ outerMap (innerMap (e x)) := by
    change ContDiffAt ℝ ∞ outerMap (k (e.symm (e x)))
    rw [e.left_inv hi]
    exact (P.smooth_coordinates j x hj).1
  have hchain : ContDiffAt ℝ ∞ (outerMap ∘ innerMap) (e x) :=
    h₂.comp (e x) h₁
  have h : DifferentiableAt ℝ (outerMap ∘ innerMap) (e x) :=
    hchain.differentiableAt (by simp)
  have hsrc : e.symm (e x) ∈ k.source := by
    rw [e.left_inv hi]
    exact mem_chart_source (TotalModel n m) x
  have near : ∀ᶠ z in 𝓝 (e x), e.symm z ∈ k.source :=
    (e.symm.continuousAt (e.map_source hi)).preimage_mem_nhds
      (k.open_source.mem_nhds hsrc)
  have he : (fun z => d (e.symm z)) =ᶠ[𝓝 (e x)] (outerMap ∘ innerMap) := by
    filter_upwards [near] with z hz
    exact congrArg (fun y => d y) (k.left_inv hz).symm
  rw [transitionD_eq_realDerivative]
  exact (h.hasFDerivAt.congr_of_eventuallyEq he).differentiableAt.hasFDerivAt

/-- The vertical complex structure in the endomorphism formulation of
Li–Sheng's definition of a complex fiber bundle. The relative Nijenhuis
expression is evaluated on constant vertical coordinate fields a and b.
The first two terms give the bracket of Ja and Jb. The last term is
minus J applied to the sum of the two mixed brackets. Every direction
of differentiation has zero base component. The second clause gives
the overlap law using the actual real differential. -/
theorem verticalComplexStructureInCharts (P : ComplexBundle n m Y f) :
    (∀ i : S × Y, ∀ z ∈ (P.chart i).target,
      ContDiffAt ℝ ∞ (P.J i) z ∧
      (∀ a : Coord m, P.J i z (P.J i z a) = -a) ∧
      ∀ a b : Coord m,
        let D := fderiv ℝ (P.J i) z
        D (0,P.J i z a) b - D (0,P.J i z b) a +
          P.J i z (D (0,b) a - D (0,a) b) = 0) ∧
    ∀ (i j : S × Y) (x : X), x ∈ (P.chart i).source →
      x ∈ (P.chart j).source →
      let T := fderiv ℝ (fun z => P.chart j ((P.chart i).symm z)) (P.chart i x)
      HasFDerivAt (fun z => P.chart j ((P.chart i).symm z)) T (P.chart i x) ∧
      ∀ a : Coord m, T (0,P.J i (P.chart i x) a) =
        (0,P.J j (P.chart j x) (T (0,a)).2) := by
  constructor
  · intro i z hz
    refine ⟨P.smooth_J i z hz,P.square_J i z hz,?_⟩
    intro a b
    have h := P.integrable i z hz a b
    unfold verticalNijenhuis at h
    exact h
  · intro i j x hi hj
    refine ⟨?_,?_⟩
    · simpa only [transitionD_eq_realDerivative] using
        adaptedChangeHasDerivative P i j x hi hj
    · intro a
      simpa only [transitionD_eq_realDerivative] using P.change_J i j x hi hj a

/-- Smoothness of a single lifted curve means continuity and all orders
of real time differentiability in each adapted chart along the curve. -/
theorem smoothTotal_iff_chartDerivatives (P : ComplexBundle n m Y f)
    (c : ℝ → X) :
    SmoothTotal P c ↔ ContinuousOn c timeInterval ∧
      ∀ t ∈ timeInterval, ∀ i : S × Y, c t ∈ (P.chart i).source →
        ∀ j : ℕ, DifferentiableWithinAt ℝ
          (iteratedDerivWithin j (fun r => P.chart i (c r)) timeInterval)
          timeInterval t := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro t ht i hi
    exact (smoothInChart_iff_timeDerivatives
      (fun r => P.chart i (c r)) t).mp (h.2 t ht i hi)
  · intro h
    refine ⟨h.1,?_⟩
    intro t ht i hi
    exact (smoothInChart_iff_timeDerivatives
      (fun r => P.chart i (c r)) t).mpr (h.2 t ht i hi)

/-- The real horizontal equation evaluates the complex coefficient matrix
on the base velocity and its conjugate. The base velocity uses the original
unit interval even when the lifted curve is restricted to `J`. -/
theorem horizontal_iff_coordinateODE (P : ComplexBundle n m Y f)
    (A : OneZeroConnection P) (γ : ℝ → S) (J : Set ℝ) (c : ℝ → X) :
    IsHorizontalOn A γ J c ↔
      ContinuousOn c J ∧
      ∀ t ∈ J, f (c t) = γ t ∧
        ∀ i : S × Y, c t ∈ (P.chart i).source →
          let b := derivWithin (fun r => chartAt (Coord n) i.1 (γ r)) timeInterval t
          HasDerivWithinAt (fun r => P.chart i (c r))
            (A.coeff i (P.chart i (c t)) (b,star b)) J t := by
  exact horizontal_iff A γ J c

/-- The complete-connection hypothesis, expanded into initial-value
problems in real coordinates. All the quantified derivatives concern
individual curves, and the only prescribed initial time is zero. -/
theorem completeConnection_iff_coordinateLifts (P : ComplexBundle n m Y f)
    (A : OneZeroConnection P) :
    CompleteConnection A ↔
      ∀ γ : ℝ → S, ContinuousOn γ timeInterval →
        (∀ s : S, ∀ t ∈ timeInterval, γ t ∈ (chartAt (Coord n) s).source →
          ∀ j : ℕ, DifferentiableWithinAt ℝ
            (iteratedDerivWithin j (fun r => chartAt (Coord n) s (γ r)) timeInterval)
            timeInterval t) →
        ∀ x : X, f x = γ 0 →
          ∃ c : ℝ → X, c 0 = x ∧ ContinuousOn c timeInterval ∧
            ∀ t ∈ timeInterval, f (c t) = γ t ∧
              ∀ i : S × Y, c t ∈ (P.chart i).source →
                let b := derivWithin (fun r => chartAt (Coord n) i.1 (γ r)) timeInterval t
                (∀ j : ℕ, DifferentiableWithinAt ℝ
                  (iteratedDerivWithin j (fun r => P.chart i (c r)) timeInterval)
                  timeInterval t) ∧
                HasDerivWithinAt (fun r => P.chart i (c r))
                  (A.coeff i (P.chart i (c t)) (b,star b)) timeInterval t := by
  constructor
  · intro h γ hγ hd x hx
    have hg := (smoothBase_iff_chartDerivatives n γ).mpr ⟨hγ,hd⟩
    obtain ⟨c,hinit,hsm,hh⟩ := h γ hg x hx
    obtain ⟨hc,hcD⟩ := (smoothTotal_iff_chartDerivatives P c).mp hsm
    have he := (horizontal_iff_coordinateODE P A γ timeInterval c).mp hh
    refine ⟨c,hinit,hc,?_⟩
    intro t ht
    exact ⟨(he.2 t ht).1,fun i hi => ⟨hcD t ht i hi,(he.2 t ht).2 i hi⟩⟩
  · intro h γ hg x hx
    obtain ⟨hγ,hd⟩ := (smoothBase_iff_chartDerivatives n γ).mp hg
    obtain ⟨c,hinit,hc,he⟩ := h γ hγ hd x hx
    refine ⟨c,hinit,(smoothTotal_iff_chartDerivatives P c).mpr ⟨hc,?_⟩,
      (horizontal_iff_coordinateODE P A γ timeInterval c).mpr ⟨hc,?_⟩⟩
    · intro t ht i hi
      exact ((he t ht).2 i hi).1
    · intro t ht
      exact ⟨(he t ht).1,fun i hi => ((he t ht).2 i hi).2⟩

private theorem smoothField (P : ComplexBundle n m Y f) (A : OneZeroConnection P)
    (i : S × Y) (D : Set ℝ) (hD : IsOpen D) (σ : ℝ → Coord n)
    (hσ : ContDiffOn ℝ ∞ σ D) :
    ContDiffOn ℝ ∞ (fun q : ℝ × TotalModel n m =>
      A.coeff i q.2 (velocityPair n (deriv σ q.1))) (D ×ˢ (P.chart i).target) := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  have hM : ContDiffAt ℝ ∞ (A.coeff i) z := by
    have h := A.smooth i ((P.chart i).symm z) ((P.chart i).map_target hz)
    rw [(P.chart i).right_inv hz] at h
    exact h
  have hd : ContDiffAt ℝ ∞ (deriv σ) t :=
    (hσ.deriv_of_isOpen hD (m := ∞) (by simp)).contDiffAt (hD.mem_nhds ht)
  have hm : ContDiffAt ℝ ∞ (fun q : ℝ × TotalModel n m => A.coeff i q.2) (t,z) :=
    hM.comp (t,z) contDiff_snd.contDiffAt
  have hm' : ContDiffAt ℝ ∞ (fun q : ℝ × TotalModel n m =>
      restrictLiftMatrix n m (A.coeff i q.2)) (t,z) :=
    (restrictLiftMatrix n m).contDiff.contDiffAt.comp (t,z) hm
  have hd' : ContDiffAt ℝ ∞ (fun q : ℝ × TotalModel n m => deriv σ q.1) (t,z) :=
    hd.comp (t,z) contDiff_fst.contDiffAt
  have hv : ContDiffAt ℝ ∞ (fun q : ℝ × TotalModel n m =>
      velocityPair n (deriv σ q.1)) (t,z) :=
    (velocityPair n).contDiff.contDiffAt.comp (t,z) hd'
  exact (hm'.clm_apply hv).contDiffWithinAt

/-- The full adapted-coordinate equation has the given real horizontal
velocity. Using both coordinate blocks permits direct comparison with the
global lift, without an assumption about its chart containment. -/
private theorem localTransportFormula (P : ComplexBundle n m Y f)
    (A : OneZeroConnection P) (γ : ℝ → S) (hg : SmoothBundlePath n γ)
    (p : ℝ) (hp : p ∈ timeInterval) (x : X) (hx : f x = γ p) :
    ∃ (i : S × Y) (I : Set ℝ) (B : Set (TotalModel n m))
        (U : ℝ × ℝ × TotalModel n m → TotalModel n m),
      x ∈ (P.chart i).source ∧ IsOpen I ∧ p ∈ I ∧
      IsOpen B ∧ P.chart i x ∈ B ∧ ContDiffOn ℝ ∞ U (I ×ˢ (I ×ˢ B)) ∧
      ∀ c : ℝ → X, IsHorizontalOn A γ timeInterval c →
        ∀ s ∈ I ∩ timeInterval, c s ∈ (P.chart i).source → P.chart i (c s) ∈ B →
          ∀ t ∈ I ∩ timeInterval, c t ∈ (P.chart i).source ∧
            P.chart i (c t) = U (s,t,P.chart i (c s)) := by
  let i : S × Y := (γ p,(P.triv (γ p) x).2)
  have hi : x ∈ (P.chart i).source := by
    refine (P.chart_source i x).mpr ⟨?_,?_⟩
    · rw [hx]
      exact P.mem_patch (γ p)
    · exact mem_chart_source (Coord m) ((P.triv (γ p) x).2)
  have hbase : γ p ∈ (chartAt (Coord n) i.1).source :=
    mem_chart_source (Coord n) (γ p)
  obtain ⟨D,σ,hD,hpD,hσ,he⟩ := hg.2 i.1 p hp hbase
  let F : ℝ × TotalModel n m → TotalModel n m :=
    fun q => A.coeff i q.2 (velocityPair n (deriv σ q.1))
  obtain ⟨I,B,U,hI,hpI,hcv,hID,hB,hxB,hU,law⟩ :=
    localChartEvolution (P.chart i) D hD F (smoothField P A i D hD σ hσ) p hpD x hi
  refine ⟨i,I,B,U,hi,hI,hpI,hB,hxB,hU,?_⟩
  intro c hc
  have htime : Convex ℝ timeInterval := convex_Icc 0 1
  have hreal := (horizontal_iff A γ timeInterval c).mp hc
  refine law (I ∩ timeInterval) (hcv.inter htime) inter_subset_left c
    (hc.1.mono inter_subset_right) ?_
  intro t ht hct
  have hv : velocity (fun r => chartAt (Coord n) i.1 (γ r)) t = deriv σ t :=
    velocityOfExtension ht.2 hD (hID ht.1) hσ he
  have hor : HasDerivWithinAt (fun r => P.chart i (c r))
      (A.coeff i (P.chart i (c t))
        (velocityPair n (velocity (fun r => chartAt (Coord n) i.1 (γ r)) t)))
      timeInterval t := (hreal.2 t ht.2).2 i hct
  rw [hv] at hor
  exact hor.mono inter_subset_right

/-- Propagate smoothness along a reference trajectory. Bidirectional
local propagation and connectedness implement continuation through the
successive local solution neighborhoods. At every restart the initial
neighborhood is restricted by continuity of the preceding smooth map. -/
private theorem smoothTrajectoryFamily (P : ComplexBundle n m Y f)
    (A : OneZeroConnection P) (γ : ℝ → S) (hg : SmoothBundlePath n γ)
    {Z : Type u} [TopologicalSpace Z] {k : Z → TotalModel n m} {x : Z}
    (hk : ContinuousAt k x) (c : Z → ℝ → X)
    (hc : ∀ y, IsHorizontalOn A γ timeInterval (c y)) (a : TransportTime)
    (ha : ChartSmoothAt k x (fun y => c y a.val)
      (chartAt (TotalModel n m) (c x a.val))) :
    ∀ t : TransportTime,
      ChartSmoothAt (fun p : TransportTime × Z => (p.1.val,k p.2))
        (t,x) (fun p => c p.2 p.1.val) (chartAt (TotalModel n m) (c x t.val)) := by
  let Good : ℝ → Prop := fun s => ChartSmoothAt k x (fun y => c y s)
    (chartAt (TotalModel n m) (c x s))
  let K := fun p : TransportTime × Z => (p.1.val,k p.2)
  let q := fun p : TransportTime × Z => c p.2 p.1.val
  let Joint : TransportTime → Prop := fun t =>
    ChartSmoothAt K (t,x) q (chartAt (TotalModel n m) (c x t.val))
  have hk' (t : TransportTime) : ContinuousAt K (t,x) := by
    have h₁ : Continuous (fun p : TransportTime × Z => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hsnd : ContinuousAt (Prod.snd : TransportTime × Z → Z) (t,x) :=
      continuous_snd.continuousAt
    have h₂ : ContinuousAt (fun p : TransportTime × Z => k p.2) (t,x) :=
      hk.comp hsnd
    exact h₁.continuousAt.prodMk h₂
  have fixed (t : TransportTime) (h : Joint t) : Good t.val :=
    restrictTime (k := k) (x := x) (t := t) (g := q)
      (e := chartAt (TotalModel n m) (c x t.val)) h
  have step (r : ℝ) (hr : r ∈ timeInterval) :
      ∃ L ∈ 𝓝[timeInterval] r, r ∈ L ∧
        ∀ s ∈ L, ∀ t : TransportTime, t.val ∈ L → Good s → Joint t := by
    obtain ⟨i,I,B,U,hrS,hI,hrI,hB,hrB,hU,law⟩ :=
      localTransportFormula P A γ hg r hr (c x r) (((hc x).2 r hr).1)
    let L : Set ℝ := {s | s ∈ I ∩ timeInterval ∧
      c x s ∈ (P.chart i).source ∧ P.chart i (c x s) ∈ B}
    have hcr : Tendsto (c x) (𝓝[timeInterval] r) (𝓝 (c x r)) := (hc x).1 r hr
    have he : Tendsto (P.chart i) (𝓝 (c x r)) (𝓝 (P.chart i (c x r))) :=
      (P.chart i).continuousAt hrS
    have hL : L ∈ 𝓝[timeInterval] r := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hI.mem_nhds hrI),
        self_mem_nhdsWithin,hcr.eventually ((P.chart i).open_source.eventually_mem hrS),
        (he.comp hcr).eventually (hB.eventually_mem hrB)] with s hs hsI hsrc hb
      exact ⟨⟨hs,hsI⟩,hsrc,hb⟩
    refine ⟨L,hL,⟨⟨hrI,hr⟩,hrS,hrB⟩,?_⟩
    intro s hs t ht hgood
    have h₁ : ChartSmoothAt k x (fun y => c y s) (P.chart i) :=
      changeOutput hk hgood hs.2.1 (P.smooth_coordinates i (c x s) hs.2.1).1
    have h₂ : ChartSmoothAt K (t,x) q (P.chart i) := by
      refine smoothRestart hk c (P.chart i) hI hB hU
        hs.1.1 hs.2.2 t ht.1.1 h₁ ?_
      intro y hsrc hb u hu
      exact law (c y) (hc y) s hs.1 hsrc hb u.val ⟨hu,u.property⟩
    exact changeOutput (hk' t) h₂ (mem_chart_source (TotalModel n m) (c x t.val))
      (P.smooth_coordinates i (c x t.val) ht.2.1).2
  have htime : Convex ℝ timeInterval := convex_Icc 0 1
  have all : ∀ r ∈ timeInterval, Good r := by
    refine propagateOnInterval htime.isPreconnected Good ?_ a.property ha
    intro r hr
    obtain ⟨L,hL,hrL,advance⟩ := step r hr
    filter_upwards [hL,self_mem_nhdsWithin] with s hs hsI
    exact ⟨fun h => fixed ⟨s,hsI⟩ (advance r hrL ⟨s,hsI⟩ hs h),
      fun h => fixed ⟨r,hr⟩ (advance s hs ⟨r,hr⟩ hrL h)⟩
  intro t
  obtain ⟨L,_,ht,advance⟩ := step t.val t.property
  exact advance t.val ht t ht (all t.val t.property)

/-- Smooth dependence and reversal of horizontal transport for a complete
(1,0)-connection. The family is realized by genuine smooth horizontal
lifts. Its identity and composition laws hold without an ordering of the
three times. Each equivalence has smooth forward and inverse fiber maps.
This establishes the smooth transport step used in the proof of Lemma
3.15. The holomorphicity criterion is a further assertion of that lemma. -/
theorem smoothHorizontalTransport (P : ComplexBundle n m Y f)
    (A : OneZeroConnection P) (hcomplete : CompleteConnection A)
    (γ : ℝ → S) (hg : SmoothBundlePath n γ) :
    ∃ T : (a t : TransportTime) → FiberAt f (γ a.val) → FiberAt f (γ t.val),
      (∀ (a : TransportTime) (x : FiberAt f (γ a.val)),
        ∃ c : ℝ → X, c a.val = x.val ∧ SmoothTotal P c ∧
          IsHorizontalOn A γ timeInterval c ∧
          ∀ t : TransportTime, (T a t x).val = c t.val) ∧
      (∀ a : TransportTime, SmoothFiberFamily (TotalModel n m)
        (f := f) (s := γ a.val) (fun p => (T a p.1 p.2).val)) ∧
      (∀ a : TransportTime, T a a = id) ∧
      (∀ a b c : TransportTime, T b c ∘ T a b = T a c) ∧
      ∀ a t : TransportTime, ∃ d : FiberAt f (γ a.val) ≃ FiberAt f (γ t.val),
        d.toFun = T a t ∧ d.invFun = T t a ∧
        SmoothFiberMap (TotalModel n m) (f := f) (s := γ a.val) (t := γ t.val) d.toFun ∧
        SmoothFiberMap (TotalModel n m) (f := f) (s := γ t.val) (t := γ a.val) d.invFun := by
  classical
  obtain ⟨hex,huniq⟩ :=
    NzLean.HolomorphicConnections.horizontalLiftThroughAnyTimeOnComplexBundle
      P A hcomplete γ hg.smoothBase
  let c : (a : TransportTime) → FiberAt f (γ a.val) → ℝ → X :=
    fun a x => Classical.choose (hex a.val a.property x.val x.property)
  have spec (a : TransportTime) (x : FiberAt f (γ a.val)) :
      c a x a.val = x.val ∧ SmoothTotal P (c a x) ∧
        IsHorizontalOn A γ timeInterval (c a x) :=
    Classical.choose_spec (hex a.val a.property x.val x.property)
  let T : (a t : TransportTime) → FiberAt f (γ a.val) → FiberAt f (γ t.val) :=
    fun a t x => ⟨c a x t.val,((spec a x).2.2.2 t.val t.property).1⟩
  have hdiag (a : TransportTime) : T a a = id := by
    funext x
    exact Subtype.ext (spec a x).1
  have htime : Convex ℝ timeInterval := convex_Icc 0 1
  have hcomp (a b t : TransportTime) : T b t ∘ T a b = T a t := by
    funext x
    apply Subtype.ext
    have he : c b (T a b x) b.val = c a x b.val := (spec b (T a b x)).1
    have eq := huniq timeInterval (by intro r hr; exact hr) htime
      (c b (T a b x)) (c a x) (spec b (T a b x)).2.2 (spec a x).2.2
      b.val b.property he
    exact eq t.property
  have hsmooth (a : TransportTime) : SmoothFiberFamily (TotalModel n m)
      (f := f) (s := γ a.val) (fun p => (T a p.1 p.2).val) := by
    intro t x
    let e := chartAt (TotalModel n m) x.val
    let k : FiberAt f (γ a.val) → TotalModel n m := fun y => e y.val
    have hx : x.val ∈ e.source := mem_chart_source _ _
    have hval : ContinuousAt (fun y : FiberAt f (γ a.val) => y.val) x :=
      continuous_subtype_val.continuousAt
    have hk : ContinuousAt k x := (e.continuousAt hx).comp hval
    have hi : ChartSmoothAt k x (fun y => c a y a.val)
        (chartAt (TotalModel n m) (c a x a.val)) := by
      rw [(spec a x).1]
      refine ⟨id,contDiff_id.contDiffAt,?_⟩
      have near : ∀ᶠ y in 𝓝 x, y.val ∈ e.source :=
        hval.preimage_mem_nhds (e.open_source.mem_nhds hx)
      filter_upwards [near] with y hy
      change c a y a.val ∈ e.source ∧ e (c a y a.val) = k y
      rw [(spec a y).1]
      exact ⟨hy,rfl⟩
    exact smoothTrajectoryFamily P A γ hg hk (c a) (fun y => (spec a y).2.2) a hi t
  have hmap (a t : TransportTime) : SmoothFiberMap (TotalModel n m)
      (f := f) (s := γ a.val) (t := γ t.val) (T a t) := by
    intro x
    exact restrictTime
      (k := fun y : FiberAt f (γ a.val) => chartAt (TotalModel n m) x.val y.val)
      (x := x) (t := t)
      (g := fun p : TransportTime × FiberAt f (γ a.val) => (T a p.1 p.2).val)
      (e := chartAt (TotalModel n m) (T a t x).val) (hsmooth a t x)
  refine ⟨T,?_,hsmooth,hdiag,hcomp,?_⟩
  · intro a x
    exact ⟨c a x,(spec a x).1,(spec a x).2.1,(spec a x).2.2,fun _ => rfl⟩
  intro a t
  have rev (i j : TransportTime) : Function.LeftInverse (T j i) (T i j) := by
    intro x
    exact congrFun ((hcomp i j i).trans (hdiag i)) x
  let d : FiberAt f (γ a.val) ≃ FiberAt f (γ t.val) :=
    { toFun := T a t
      invFun := T t a
      left_inv := rev a t
      right_inv := rev t a }
  exact ⟨d,rfl,rfl,hmap a t,hmap t a⟩

end Bundle

end ComplexFiberBundle.Geometry.ParallelTransport
