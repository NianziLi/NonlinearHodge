import ComplexFiberBundle.Geometry.HolomorphicConnections.RadialTransportCharts
import ComplexFiberBundle.Geometry.HolomorphicConnections.HolomorphicProductOverBase

/- Li–Sheng Proposition 2.24. This local form of the radial argument
uses complex smooth transition maps. It lets us exhibit a coordinate ball
about every point directly from a complex C¹ atlas, without taking an
analytic expansion theorem in several variables as an extra hypothesis. -/
open ComplexFiberBundle.Geometry.HolomorphicConnections.Radial
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval)
open ComplexFiberBundle.Geometry.ParallelTransport

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.LocalRadial
noncomputable section
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
universe u

variable {n : ℕ} {S : Type u} [TopologicalSpace S] [ChartedSpace (Coord n) S]

/-- Holomorphic coordinates with a target star-shaped about `chart center`.
The segment condition includes ordinary Euclidean coordinate balls and is
independent of the choice of norm on the finite-dimensional coordinate model.
Complex smoothness in both directions is tested on all overlaps with the base atlas. -/
structure CoordinateBall (n : ℕ) (S : Type u) [TopologicalSpace S]
    [ChartedSpace (Coord n) S] where
  chart : OpenPartialHomeomorph S (Coord n)
  center : S
  center_mem : center ∈ chart.source
  target_star : ∀ w ∈ chart.target, ∀ t ∈ timeInterval,
    (1-t) • chart center + t • w ∈ chart.target
  toAtlas : ∀ (a : S) (w : Coord n), w ∈ chart.target →
    chart.symm w ∈ (chartAt (Coord n) a).source →
    ContDiffAt ℂ ∞ (fun p => chartAt (Coord n) a (chart.symm p)) w
  fromAtlas : ∀ (a : S) (w : Coord n), w ∈ (chartAt (Coord n) a).target →
    (chartAt (Coord n) a).symm w ∈ chart.source →
    ContDiffAt ℂ ∞ (fun p => chart ((chartAt (Coord n) a).symm p)) w

def SmoothInverseChart (e : OpenPartialHomeomorph S (Coord n)) : Prop :=
  ∀ (a : S) (w : Coord n), w ∈ e.target →
    e.symm w ∈ (chartAt (Coord n) a).source →
    ContDiffAt ℝ ∞ (fun p => chartAt (Coord n) a (e.symm p)) w

lemma CoordinateBall.inverseSmooth (B : CoordinateBall n S) :
    SmoothInverseChart B.chart :=
  fun a w hw ha => (B.toAtlas a w hw ha).restrict_scalars ℝ

lemma CoordinateBall.directSmooth (B : CoordinateBall n S) (a : S) (w : Coord n)
    (hw : w ∈ (chartAt (Coord n) a).target)
    (ha : (chartAt (Coord n) a).symm w ∈ B.chart.source) :
    ContDiffAt ℝ ∞ (fun p => B.chart ((chartAt (Coord n) a).symm p)) w :=
  (B.fromAtlas a w hw ha).restrict_scalars ℝ

private def segment (x y : Coord n) (t : ℝ) := (1-t) • x + t • y

private lemma segmentSmooth (x y : Coord n) : ContDiff ℝ ∞ (segment x y) :=
  ((contDiff_const.sub contDiff_id).smul contDiff_const).add
    (contDiff_id.smul contDiff_const)

private def straight (e : OpenPartialHomeomorph S (Coord n))
    (he : SmoothInverseChart e) (a b : S) (ha : a ∈ e.source) (hb : b ∈ e.source)
    (hm : ∀ t ∈ timeInterval, segment (e a) (e b) t ∈ e.target) : Route n a b where
  path t := e.symm (segment (e a) (e b) t)
  smooth := by
    let σ := segment (e a) (e b)
    have hσ : ContDiff ℝ ∞ σ := segmentSmooth _ _
    refine ⟨e.symm.continuousOn.comp hσ.continuous.continuousOn
      (fun t ht => hm t ht),?_⟩
    intro x t ht hx
    let d := e.symm.trans (chartAt (Coord n) x)
    let D := σ ⁻¹' d.source
    have hD : IsOpen D := d.open_source.preimage hσ.continuous
    have htD : t ∈ D := ⟨hm t ht,hx⟩
    refine ⟨D,fun r => chartAt (Coord n) x (e.symm (σ r)),hD,htD,?_,
      fun _ _ => rfl⟩
    intro r hr
    have hr' : σ r ∈ d.source := hr
    exact ((he x (σ r) hr'.1 hr'.2).comp r hσ.contDiffAt).contDiffWithinAt
  initial := by simp [segment,e.left_inv ha]
  terminal := by simp [segment,e.left_inv hb]

lemma CoordinateBall.segmentMem (B : CoordinateBall n S) (s : B.chart.source)
    (t : ℝ) (ht : t ∈ timeInterval) :
    segment (B.chart B.center) (B.chart s.val) t ∈ B.chart.target := by
  exact B.target_star (B.chart s.val) (B.chart.map_source s.property) t ht

/-- The radial path has its actual affine coordinate formula at every time. -/
def CoordinateBall.ray (B : CoordinateBall n S) (s : B.chart.source) :
    Route n B.center s.val :=
  straight B.chart B.inverseSmooth B.center s.val B.center_mem s.property
    (B.segmentMem s)

lemma CoordinateBall.ray_formula (B : CoordinateBall n S) (s : B.chart.source)
    (t : ℝ) : (B.ray s).path t =
      B.chart.symm ((1-t) • B.chart B.center + t • B.chart s.val) := rfl

/-- Both orientations are obtained by choosing `k` to be the identity or
`reverseTime`. The parameter ranges in the coordinate model of the base. -/
lemma CoordinateBall.family (B : CoordinateBall n S) {Z : Type*}
    (s : Z → B.chart.source) (z : Z) (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (hm : MapsTo k timeInterval timeInterval) :
    PathFamilyAt n (fun y => B.chart (s y).val)
      (fun y t => (B.ray (s y)).path (k t)) z := by
  intro a r hr ha
  let L (p : ℝ × Coord n) := (1-k p.1) • B.chart B.center + k p.1 • p.2
  have hl : ContDiff ℝ ∞ L :=
    ((contDiff_const.sub (hk.comp contDiff_fst)).smul contDiff_const).add
      ((hk.comp contDiff_fst).smul contDiff_snd)
  let e := B.chart.symm.trans (chartAt (Coord n) a)
  let w := B.chart (s z).val
  have hsrc : (r,w) ∈ L ⁻¹' e.source :=
    ⟨B.segmentMem (s z) (k r) (hm hr),ha⟩
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp
    ((e.open_source.preimage hl.continuous).mem_nhds hsrc)
  refine ⟨Metric.ball r ε,Metric.ball w ε,
    fun p => chartAt (Coord n) a (B.chart.symm (L p)),
    Metric.isOpen_ball,Metric.mem_ball_self hε,Metric.isOpen_ball,
    Metric.mem_ball_self hε,?_,?_⟩
  · intro p hp
    have hball : p ∈ Metric.ball (r,w) ε := by
      change max (dist p.1 r) (dist p.2 w) < ε
      exact max_lt_iff.mpr ⟨hp.1,hp.2⟩
    have h : L p ∈ e.source := hsub hball
    exact ((B.inverseSmooth a _ h.1 h.2).comp p hl.contDiffAt).contDiffWithinAt
  · intro y _ t _
    rfl


variable [T2Space S] [IsManifold 𝓘(ℂ,Coord n) 1 S]

omit [T2Space S] in
theorem smoothTransition (s t : S) (w : Coord n)
    (hw : w ∈ (chartAt (Coord n) s).target)
    (ht : (chartAt (Coord n) s).symm w ∈ (chartAt (Coord n) t).source) :
    ContDiffAt ℂ ∞ (fun z => chartAt (Coord n) t ((chartAt (Coord n) s).symm z)) w := by
  let e := chartAt (Coord n) s
  let d := chartAt (Coord n) t
  let U := e.target ∩ e.symm ⁻¹' d.source
  have ho : IsOpen U := e.symm.isOpen_inter_preimage d.open_source
  have hi : ContMDiffOn 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) 1 e.symm e.target := contMDiffOn_chart_symm
  have hd : ContMDiffOn 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) 1 d d.source := contMDiffOn_chart
  have h : DifferentiableOn ℂ (fun z => d (e.symm z)) U := by
    intro z hz
    have h' := (hd.contMDiffAt (d.open_source.mem_nhds hz.2)).comp z
      (hi.contMDiffAt (e.open_target.mem_nhds hz.1))
    exact ((contMDiffAt_iff_contDiffAt.mp h').differentiableAt (by simp)).differentiableWithinAt
  exact (differentiableOn_contDiffOn_complex ho h).contDiffAt (ho.mem_nhds ⟨hw,ht⟩)

omit [T2Space S] in
theorem centeredBall (s : S) : ∃ B : CoordinateBall n S, s ∈ B.chart.source := by
  let e := chartAt (Coord n) s
  have hs : s ∈ e.source := mem_chart_source _ _
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hs))
  let U := Metric.ball (e s) ε
  let β := (e.symm.restr U).symm
  have trg : β.target = U := by
    change (e.symm.restr U).source = U
    rw [OpenPartialHomeomorph.restr_source,Metric.isOpen_ball.interior_eq]
    exact inter_eq_right.mpr hsub
  have src : β.source ⊆ e.source := by
    intro x hx
    exact hx.1
  have mem : s ∈ β.source := ⟨hs,mem_interior_iff_mem_nhds.mpr (Metric.ball_mem_nhds (e s) hε)⟩
  refine ⟨⟨β,s,mem,?_,?_,?_⟩,mem⟩
  · intro w hw t ht
    rw [trg] at hw ⊢
    exact (convex_ball (e s) ε) (Metric.mem_ball_self hε) hw
      (sub_nonneg.mpr ht.2) ht.1 (by ring)
  · intro a w hw ha
    rw [trg] at hw
    exact smoothTransition s a w (hsub hw) ha
  · intro a w hw ha
    exact smoothTransition a s w hw (src ha)
end
end ComplexFiberBundle.Geometry.HolomorphicConnections.LocalRadial

open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.HolomorphicConnections.RealBundleTransport
open NzLean.HolomorphicConnections.Definition310 (timeInterval)
open ComplexFiberBundle.Geometry.ParallelTransport

namespace ComplexFiberBundle.Geometry.HolomorphicConnections
noncomputable section
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
universe u

namespace LocalRadial

abbrev Above {X S : Type u} (f : X → S) (U : Set S) := {x : X // f x ∈ U}

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S} {P : ComplexBundle n m Y f} {b : S}

private lemma firstCoordinate (P : ComplexBundle n m Y f) (i : S × Y) (x : X)
    (hx : x ∈ (P.chart i).source) :
    (P.chart i x).1 = chartAt (Coord n) i.1 (f x) := by
  exact congrArg Prod.fst (P.chart_eq i x hx)

/-- The fiber equivalence is the two endpoint transports in the prescribed
order. Its inverse is the two reverse transports. -/
def slice (A : OneZeroConnection P) (hc : CompleteConnection A)
    (B : CoordinateBall n S) (η : Route n b B.center) (s : B.chart.source) :
    FiberAt f b ≃ FiberAt f s.val :=
  (endpointEquiv A hc η).trans (endpointEquiv A hc (B.ray s))

def baseOf (B : CoordinateBall n S) (x : Above f B.chart.source) : B.chart.source :=
  ⟨f x.val,x.property⟩

def pointOf (B : CoordinateBall n S) (x : Above f B.chart.source) :
    FiberAt f (baseOf B x).val := ⟨x.val,rfl⟩

private def assemble (f : X → S) (U : Set S) :
    (Σ s : U, FiberAt f s.val) ≃ Above f U where
  toFun p := ⟨p.2.val,by rw [p.2.property]; exact p.1.property⟩
  invFun x := ⟨⟨f x.val,x.property⟩,⟨x.val,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨s,hs⟩,⟨x,hx⟩⟩
    change f x = s at hx
    subst s
    rfl
  right_inv := fun _ => rfl

private def onSlices (U : Set S) (e : ∀ s : U, FiberAt f b ≃ FiberAt f s.val) :
    (U × FiberAt f b) ≃ (Σ s : U, FiberAt f s.val) where
  toFun p := ⟨p.1,e p.1 p.2⟩
  invFun q := (q.1,(e q.1).symm q.2)
  left_inv := by
    rintro ⟨s,y⟩
    exact congrArg (fun w => (s,w)) ((e s).symm_apply_apply y)
  right_inv := by
    rintro ⟨s,y⟩
    exact congrArg (fun w => (⟨s,w⟩ : Σ r : U, FiberAt f r.val))
      ((e s).apply_symm_apply y)

/-- The radial trivialization as an equivalence of the actual spaces. -/
def chartEquiv (A : OneZeroConnection P) (hc : CompleteConnection A)
    (B : CoordinateBall n S) (η : Route n b B.center) :
    (B.chart.source × FiberAt f b) ≃ Above f B.chart.source :=
  (onSlices B.chart.source (slice A hc B η)).trans (assemble f B.chart.source)

lemma chart_projection (A : OneZeroConnection P) (hc : CompleteConnection A)
    (B : CoordinateBall n S) (η : Route n b B.center)
    (p : B.chart.source × FiberAt f b) :
    f (chartEquiv A hc B η p).val = p.1.val := (slice A hc B η p.1 p.2).property

lemma chart_forward (A : OneZeroConnection P) (hc : CompleteConnection A)
    (B : CoordinateBall n S) (η : Route n b B.center)
    (s : B.chart.source) (y : FiberAt f b) :
    (chartEquiv A hc B η (s,y)).val =
      (endpoint A hc (B.ray s) (endpoint A hc η y)).val := rfl

lemma chart_backward (A : OneZeroConnection P) (hc : CompleteConnection A)
    (B : CoordinateBall n S) (η : Route n b B.center) (x : Above f B.chart.source) :
    (chartEquiv A hc B η).symm x =
      (baseOf B x,endpoint A hc η.reverse
        (endpoint A hc (B.ray (baseOf B x)).reverse (pointOf B x))) := rfl

/-- Smoothness in the product chart on the source and ordinary total-space
charts on the target. The inverse has smooth base and fiber components.
The extension in the ambient model implements the usual smooth slice atlas. -/
def SmoothOver (B : CoordinateBall n S)
    (e : (B.chart.source × FiberAt f b) ≃ Above f B.chart.source) : Prop :=
  (∀ p, f (e p).val = p.1.val) ∧ Continuous e ∧ Continuous e.symm ∧
  (∀ p : B.chart.source × FiberAt f b,
    ModelSmoothAt (TotalModel n m)
      (fun q : B.chart.source × FiberAt f b =>
        (B.chart q.1.val,chartAt (TotalModel n m) p.2.val q.2.val)) p
      (fun q => (e q).val)) ∧
  ∀ x : Above f B.chart.source,
    let k := fun y : Above f B.chart.source => chartAt (TotalModel n m) x.val y.val
    SmoothGerm k x (fun y => B.chart (e.symm y).1.val) ∧
      ModelSmoothAt (TotalModel n m) k x (fun y => (e.symm y).2.val)

private lemma forwardSmooth (A : OneZeroConnection P) (hc : CompleteConnection A)
    (B : CoordinateBall n S) (η : Route n b B.center)
    (p : B.chart.source × FiberAt f b) :
    ModelSmoothAt (TotalModel n m)
      (fun q : B.chart.source × FiberAt f b =>
        (B.chart q.1.val,chartAt (TotalModel n m) p.2.val q.2.val)) p
      (fun q => (chartEquiv A hc B η q).val) := by
  let Z := B.chart.source × FiberAt f b
  let k (q : Z) := (B.chart q.1.val,chartAt (TotalModel n m) p.2.val q.2.val)
  have h₁ : Continuous (fun q : Z => q.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous (fun q : Z => q.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hk : ContinuousAt k p := by
    have hb : ContinuousAt (fun q : Z => B.chart q.1.val) p :=
      Tendsto.comp (B.chart.continuousAt p.1.property) h₁.continuousAt
    have hx : ContinuousAt (fun q : Z => chartAt (TotalModel n m) p.2.val q.2.val) p :=
      Tendsto.comp ((chartAt (TotalModel n m) p.2.val).continuousAt
        (mem_chart_source _ _)) h₂.continuousAt
    exact hb.prodMk hx
  have hv : SmoothGerm k p (fun q : Z => B.chart q.1.val) :=
    ⟨Prod.fst,contDiff_fst.contDiffAt,Eventually.of_forall fun _ => rfl⟩
  have hp : ModelSmoothAt (TotalModel n m) k p (fun q : Z => q.2.val) :=
    ⟨h₂.continuousAt,Prod.snd,contDiff_snd.contDiffAt,Eventually.of_forall fun _ => rfl⟩
  have hη := smoothFixedEndpoint A hc η (fun q : Z => q.2) hk hp
  have hf := B.family (fun q : Z => q.1) p (fun t => t) contDiff_id (fun _ h => h)
  exact smoothEndpoint A hc (a := fun _ : Z => B.center) (b := fun q : Z => q.1.val)
    (fun q => B.ray q.1) (fun q => endpoint A hc η q.2) hk hv hf hη

private lemma projectionGerm (P : ComplexBundle n m Y f) (B : CoordinateBall n S)
    (x : Above f B.chart.source) :
    SmoothGerm (fun y : Above f B.chart.source => chartAt (TotalModel n m) x.val y.val)
      x (fun y => B.chart (f y.val)) := by
  let k := fun y : Above f B.chart.source => chartAt (TotalModel n m) x.val y.val
  have h0 : ModelSmoothAt (TotalModel n m) k x
      (fun y : Above f B.chart.source => y.val) :=
    ⟨continuous_subtype_val.continuousAt,id,contDiff_id.contDiffAt,
      Eventually.of_forall fun _ => rfl⟩
  obtain ⟨i,hi⟩ := P.covers x.val
  let e := chartAt (Coord n) i.1
  have hb : f x.val ∈ e.source := inBaseChart P i _ hi
  have h₁ : SmoothGerm k x (fun y => (P.chart i y.val).1) :=
    (adaptedGerm P h0 i hi).post contDiff_fst.contDiffAt
  have h₂ : ContDiffAt ℝ ∞ (fun v => B.chart (e.symm v)) (P.chart i x.val).1 := by
    rw [firstCoordinate P i _ hi]
    apply B.directSmooth i.1 _ (e.map_source hb)
    rw [e.left_inv hb]
    exact x.property
  refine (h₁.post h₂).congr ?_
  filter_upwards [h0.1.preimage_mem_nhds ((P.chart i).open_source.mem_nhds hi)] with y hy
  change B.chart (f y.val) = B.chart (e.symm (P.chart i y.val).1)
  rw [firstCoordinate P i _ hy]
  exact congrArg B.chart (e.left_inv (inBaseChart P i _ hy)).symm

private lemma backwardSmooth (A : OneZeroConnection P) (hc : CompleteConnection A)
    (B : CoordinateBall n S) (η : Route n b B.center) (x : Above f B.chart.source) :
    let k := fun y : Above f B.chart.source => chartAt (TotalModel n m) x.val y.val
    SmoothGerm k x (fun y => B.chart ((chartEquiv A hc B η).symm y).1.val) ∧
      ModelSmoothAt (TotalModel n m) k x
        (fun y => ((chartEquiv A hc B η).symm y).2.val) := by
  let Z := Above f B.chart.source
  let k := fun y : Z => chartAt (TotalModel n m) x.val y.val
  have hk : ContinuousAt k x :=
    ((chartAt (TotalModel n m) x.val).continuousAt (mem_chart_source _ _)).comp
      continuous_subtype_val.continuousAt
  have h0 : ModelSmoothAt (TotalModel n m) k x (fun y : Z => y.val) :=
    ⟨continuous_subtype_val.continuousAt,id,contDiff_id.contDiffAt,
      Eventually.of_forall fun _ => rfl⟩
  have hv := projectionGerm P B x
  have hf := B.family (baseOf B (f := f)) x reverseTime reverseSmooth reverseMaps
  have hr := smoothEndpoint A hc (a := fun y : Z => f y.val)
    (b := fun _ => B.center) (fun y => (B.ray (baseOf B y)).reverse)
    (pointOf B) hk hv hf h0
  exact ⟨hv,smoothFixedEndpoint A hc η.reverse
    (fun y : Z => endpoint A hc (B.ray (baseOf B y)).reverse (pointOf B y)) hk hr⟩

lemma chartSmooth (A : OneZeroConnection P) (hc : CompleteConnection A)
    (B : CoordinateBall n S) (η : Route n b B.center) :
    SmoothOver (m := m) B (chartEquiv A hc B η) := by
  let e := chartEquiv A hc B η
  have hf : Continuous (fun p => (e p).val) :=
    continuous_iff_continuousAt.mpr (fun p => (forwardSmooth A hc B η p).1)
  have hb : Continuous (fun x => (e.symm x).2.val) :=
    continuous_iff_continuousAt.mpr (fun x => (backwardSmooth A hc B η x).2.1)
  have ha : Continuous (fun x : Above f B.chart.source => f x.val) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let k := fun y : Above f B.chart.source => chartAt (TotalModel n m) x.val y.val
    have hk : ContinuousAt k x :=
      ((chartAt (TotalModel n m) x.val).continuousAt (mem_chart_source _ _)).comp
        continuous_subtype_val.continuousAt
    have h := Tendsto.comp (B.chart.symm.continuousAt (B.chart.map_source x.property))
      ((projectionGerm P B x).cont hk)
    have he : (fun y : Above f B.chart.source => B.chart.symm (B.chart (f y.val))) =
        (fun y => f y.val) := funext fun y => B.chart.left_inv y.property
    change ContinuousAt (fun y : Above f B.chart.source =>
      B.chart.symm (B.chart (f y.val))) x at h
    rw [he] at h
    exact h
  have he : Continuous e := hf.subtype_mk (fun p => (e p).property)
  have h₁ : Continuous (fun x => (e.symm x).1) :=
    ha.subtype_mk (fun x => x.property)
  have h₂ : Continuous (fun x => (e.symm x).2) :=
    hb.subtype_mk (fun x => (e.symm x).2.property)
  exact ⟨chart_projection A hc B η,he,h₁.prodMk h₂,
    forwardSmooth A hc B η,backwardSmooth A hc B η⟩

lemma sliceBiholomorphic (A : OneZeroConnection P) (hc : CompleteConnection A)
    (hA : Intrinsic.Lifting A (-(Intrinsic.j0 n)) ∧ Intrinsic.Lifting A (Intrinsic.j0 n))
    (B : CoordinateBall n S) (η : Route n b B.center) (s : B.chart.source) :
    Intrinsic.FiberBiholomorphic P (fun y => slice A hc B η s y) := by
  have he : (fun y => slice A hc B η s y) = endpoint A hc (η.chain (B.ray s)) := by
    funext y
    rw [endpointChain]
    rfl
  rw [he]
  exact endpointBiholomorphic A hc hA _

end LocalRadial

end
end ComplexFiberBundle.Geometry.HolomorphicConnections
