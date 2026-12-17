import ComplexFiberBundle.Geometry.HolomorphicConnections.CoordinateRays

/-!
Li–Sheng, Connections, metrics and Higgs fields on complex fiber bundles,
arXiv:2602.13838v3, proof of Proposition 2.24, source line 783.

The common fiber is the level set over the fixed base point. The forward
chart first transports to the center and then along the coordinate ray.
The inverse traverses the two paths in reverse order. Smoothness is expressed
by local smooth extensions in the real ambient charts, as in the parallel
transport library. In adapted coordinates the fibers are level slices.
Lemma 3.15 applies to each route and to smooth concatenations, including
the route describing a change of trivialization on a fiber.
-/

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

namespace Radial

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

/-- The fields in the intrinsic bracket criterion and the doubled real and
imaginary parts of the positive complexified lift, expressed using the given
real splitting. The two choices of sign for `j0` give the positive lift and
its conjugate. The projection and overlap laws of `OneZeroConnection` use
`ComplexBundle.projectionD` and `transitionD`, respectively the real Fréchet
derivatives of the coordinate projection and the coordinate changes. -/
lemma liftingCoordinates (R : RealSplitting P) (r : OneZeroConnection P)
    (i : S × Y) (z : TotalModel n m)
    (hr : ∀ v : Coord n, R.lift i z v = r.toReal.lift i z v)
    (B : TotalModel n m → Coord n) (W : TotalModel n m → Coord m) :
    Intrinsic.horiz r i B z = R.lift i z (B z) ∧
    Intrinsic.rotate P i W z = P.J i z (W z) ∧
    doubledParts (positive (r.coeff i z) (B z)) =
      (R.lift i z (B z), -(R.lift i z (Complex.I • B z))) := by
  refine ⟨(hr (B z)).symm,rfl,?_⟩
  rw [hr (B z),hr (Complex.I • B z)]
  exact Intrinsic.H_positive r i (B z) z

/-- The fiber derivative in the intrinsic holomorphicity test uses genuine
local fiber coordinates. Near the indicated point the inverse slice fixes
the first coordinate and varies the second coordinate by the identity. -/
lemma fiberSliceCoordinates (P : ComplexBundle n m Y f) {s : S}
    (i : S × Y) (p : FiberAt f s) (hp : p.val ∈ (P.chart i).source) :
    Intrinsic.inverseSlice P i p (P.chart i p.val).2 = p ∧
    ∀ᶠ v in 𝓝 ((P.chart i p.val).2),
      (Intrinsic.inverseSlice P i p v).val ∈ (P.chart i).source ∧
      P.chart i (Intrinsic.inverseSlice P i p v).val = ((P.chart i p.val).1,v) := by
  obtain ⟨D,hD,hm,he,hv⟩ := Intrinsic.realParameters P i p hp
  refine ⟨he,?_⟩
  filter_upwards [hD.mem_nhds hm] with v h
  rw [firstCoordinate P i p.val hp,p.property]
  exact hv v h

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

/-- Inclusion of a level set into the actual inverse image of a chart. -/
def includeFiber (B : CoordinateBall n S) (s : S) (hs : s ∈ B.chart.source)
    (x : FiberAt f s) : Above f B.chart.source :=
  ⟨x.val,by rw [x.property]; exact hs⟩

/-- The second component of the change of the two constructed charts on
an overlap, evaluated at the specified base point. -/
def transition (A : OneZeroConnection P) (hc : CompleteConnection A)
    (B C : CoordinateBall n S) (η : Route n b B.center) (ξ : Route n b C.center)
    (s : S) (hs : s ∈ B.chart.source) (ht : s ∈ C.chart.source)
    (y : FiberAt f b) : FiberAt f b :=
  ((chartEquiv A hc C ξ).symm
    (includeFiber C s ht (slice A hc B η ⟨s,hs⟩ y))).2

private lemma inverseSliceValue (A : OneZeroConnection P) (hc : CompleteConnection A)
    (B : CoordinateBall n S) (η : Route n b B.center) (s : S)
    (hs : s ∈ B.chart.source) (x : FiberAt f s) :
    ((chartEquiv A hc B η).symm (includeFiber B s hs x)).2 =
      (slice A hc B η ⟨s,hs⟩).symm x := by
  rcases x with ⟨x,hx⟩
  subst s
  rfl

lemma transitionBiholomorphic (A : OneZeroConnection P) (hc : CompleteConnection A)
    (hA : Intrinsic.Lifting A (-(Intrinsic.j0 n)) ∧ Intrinsic.Lifting A (Intrinsic.j0 n))
    (B C : CoordinateBall n S) (η : Route n b B.center) (ξ : Route n b C.center)
    (s : S) (hs : s ∈ B.chart.source) (ht : s ∈ C.chart.source) :
    Intrinsic.FiberBiholomorphic P (transition A hc B C η ξ s hs ht) := by
  let g := ((η.chain (B.ray ⟨s,hs⟩)).chain (C.ray ⟨s,ht⟩).reverse).chain ξ.reverse
  have he : transition A hc B C η ξ s hs ht = endpoint A hc g := by
    funext y
    unfold transition g
    rw [inverseSliceValue,endpointChain,endpointChain,endpointChain]
    rfl
  rw [he]
  exact endpointBiholomorphic A hc hA g

end Radial

open Radial

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S}

/-- Smooth radial trivializations with the common complex fiber over `b`.
The equality of lifts on chart sources expresses that `r` is the positive
complexified restriction of `R`. The two intrinsic lifting conditions are
the relative and mixed relative holomorphicity conditions of Lemma 3.15.
The first conclusion identifies the endpoint maps with the horizontal
solutions of the specified real splitting. -/
theorem smoothRadialTransportCharts (P : ComplexBundle n m Y f) [ConnectedSpace S]
    (hcompact : ∀ s : S, IsCompact (f ⁻¹' ({s} : Set S)))
    (R : RealSplitting P) (r : OneZeroConnection P)
    (hr : ∀ (i : S × Y) (x : X), x ∈ (P.chart i).source → ∀ v : Coord n,
      R.lift i (P.chart i x) v = r.toReal.lift i (P.chart i x) v)
    (hrel : Intrinsic.Lifting r (-(Intrinsic.j0 n)))
    (hmix : Intrinsic.Lifting r (Intrinsic.j0 n)) (b : S) :
    ∃ hc : CompleteConnection r,
      (∀ (a d : S) (g : Route n a d) (x : FiberAt f a),
        (∃ c : ℝ → X, c 0 = x.val ∧ HorizontalOn R g.path timeInterval c ∧
          c 1 = (endpoint r hc g x).val) ∧
        (∀ c : ℝ → X, c 0 = x.val → HorizontalOn R g.path timeInterval c →
          (endpoint r hc g x).val = c 1) ∧
        Intrinsic.FiberBiholomorphic P (endpoint r hc g)) ∧
      (∀ B : CoordinateBall n S, Nonempty (Route n b B.center) ∧
        ∀ η : Route n b B.center,
          SmoothOver (m := m) B (chartEquiv r hc B η) ∧
          (∀ (s : B.chart.source) (y : FiberAt f b),
            (chartEquiv r hc B η (s,y)).val =
              (endpoint r hc (B.ray s) (endpoint r hc η y)).val) ∧
          (∀ x : Above f B.chart.source,
            (chartEquiv r hc B η).symm x =
              (baseOf B x,endpoint r hc η.reverse
                (endpoint r hc (B.ray (baseOf B x)).reverse (pointOf B x)))) ∧
          (∀ s : B.chart.source,
            Intrinsic.FiberBiholomorphic P (fun y => slice r hc B η s y))) ∧
      (∀ (B C : CoordinateBall n S) (η : Route n b B.center) (ξ : Route n b C.center)
        (s : S) (hs : s ∈ B.chart.source) (ht : s ∈ C.chart.source),
        Intrinsic.FiberBiholomorphic P (transition r hc B C η ξ s hs ht)) := by
  let hc := completeOfCompact r hcompact
  have hA := And.intro hrel hmix
  have he (γ : ℝ → S) (c : ℝ → X) :
      HorizontalOn R γ timeInterval c ↔ HorizontalOn r.toReal γ timeInterval c := by
    constructor
    all_goals
      intro h
      refine ⟨h.1,fun t ht => ⟨(h.2 t ht).1,?_⟩⟩
      intro i hi
      simpa only [hr i (c t) hi] using (h.2 t ht).2 i hi
  refine ⟨hc,?_,?_,?_⟩
  · intro a d g x
    obtain ⟨c,h0,hc',h1⟩ := endpointLift r hc g x
    exact ⟨⟨c,h0,(he _ _).mpr hc',h1⟩,
      fun w hw0 hw => endpointValue r hc g x w hw0 ((he _ _).mp hw),
      endpointBiholomorphic r hc hA g⟩
  · intro B
    refine ⟨routeExists b B.center,?_⟩
    intro η
    exact ⟨chartSmooth r hc B η,chart_forward r hc B η,
      chart_backward r hc B η,sliceBiholomorphic r hc hA B η⟩
  · intro B C η ξ s hs ht
    exact transitionBiholomorphic r hc hA B C η ξ s hs ht

end
end ComplexFiberBundle.Geometry.HolomorphicConnections
