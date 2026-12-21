import NonlinearBKNMorphism.Geometry.Sections.TotalConnection
import NonlinearBKNMorphism.Geometry.HarmonicMetric.CenteredPullback

/-!
# Harmonic metric atlas from a cover of the section

The transition and cocycle identities are derived on actual coordinate
overlaps. Neither the nonlinear lifts nor their first jets require any
additional compatibility hypothesis.
-/


noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z r
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z} {ι : Type r}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {u : SmoothSection B E P.f}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)
local instance overlapRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
namespace Centered

variable (C C' : Centered P u) {s : S} (hs : s ∈ C.base.source) (hs' : s ∈ C'.base.source)

abbrev K := C.product.transition C'.product
abbrev σ := C'.base ∘ C.base.symm

include hs in
theorem base_eq : C.σ C' (C.base s) = C'.base s := congrArg C'.base (C.base.left_inv hs)

include hs hs' in
theorem base_hol : DifferentiableAt ℂ (C.σ C') (C.base s) := by
  have h := (C'.product.base_hol hs').comp_of_eq (C.product.inv_hol (C.base.map_source hs))
    (C.base.left_inv hs)
  exact (contMDiffAt_iff_contDiffAt.mp h).differentiableAt two_ne_zero

include hs hs' in
theorem change_direction (v : B) :
    Linearization.baseD C'.base.symm (C'.base s) (fderiv ℂ (C.σ C') (C.base s) v) =
      Linearization.baseD C.base.symm (C.base s) v := by
  have h : C'.base.symm ∘ (C.σ C') =ᶠ[𝓝 (C.base s)] C.base.symm := by
    have e : C.base.symm (C.base s) ∈ C'.base.source := by rwa [C.base.left_inv hs]
    filter_upwards [(C.base.symm.continuousAt (C.base.map_source hs)).eventually
      (C'.base.open_source.mem_nhds e)] with t ht
    exact C'.base.left_inv ht
  have d := (C.base_hol C' hs hs').hasFDerivAt.restrictScalars ℝ
  have h' : MDifferentiableAt IB IB C'.base.symm (C.σ C' (C.base s)) := by
    rw [C.base_eq C' hs]
    exact (C'.product.invBaseAt (C'.base.map_source hs')).mdifferentiableAt (by simp)
  have e := h.mfderiv_eq (I := IB) (I' := IB)
  rw [mfderiv_comp _ h' d.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    d.fderiv,C.base_eq C' hs] at e
  exact DFunLike.congr_fun e v

include hs hs' in
theorem regular_K : Regular (C.K C') (C.base s) := by
  have h := C.product.transition_smooth C'.product (x := u.map s)
    (C.source s hs) (C'.source s hs')
  have hn := C.product.transition_near C'.product (x := u.map s)
    (C.source s hs) (C'.source s hs')
  have e : C.product.c (u.map s) = (C.base s,0) := C.section_coord hs
  rw [e] at h hn
  have d : ContinuousAt (fun t => (t,(0:E))) (C.base s) := continuousAt_id.prodMk_nhds continuousAt_const
  exact ⟨h.of_le (by simp),(d.eventually hn).mono fun _ ht => ht.fiber⟩

include hs hs' in
theorem center_K : C.K C' (C.base s,0) = 0 := by
  change C'.product.g (C.total.symm (C.base s,0)) = 0
  rw [C.inverse hs]
  exact C'.zero s hs'

include hs hs' in
theorem germ :
    ∀ᶠ z in 𝓝 (0:E),
      (C.base s,z) ∈ C.total.target ∧
      (C'.base s,C.K C' (C.base s,z)) ∈ C'.total.target ∧
      C'.total.symm (C'.base s,C.K C' (C.base s,z)) = C.total.symm (C.base s,z) ∧
      FiberChange P C.base C.base.symm C.product.g C'.product.g (C.K C')
        (C.base s) z (C.total.symm (C.base s,z)) := by
  have h : C.total.symm (C.base s,0) ∈ C'.total.source := by
    rw [C.inverse hs]
    exact C'.source s hs'
  have k : ContinuousAt (fun z : E => (C.base s,z)) 0 := continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [k.eventually (C.total.open_target.mem_nhds (C.target hs)),
    ((C.total.symm.continuousAt (C.target hs)).comp k).eventually (C'.total.open_source.mem_nhds h)]
    with z hz hz'
  have hπ : P.f (C.total.symm (C.base s,z)) = s :=
    (C.product.projection (y := (C.base s,z)) hz).trans (C.base.left_inv hs)
  have e : (C'.base s,C.K C' (C.base s,z)) = C'.total (C.total.symm (C.base s,z)) :=
    Prod.ext ((congrArg C'.base hπ.symm).trans (C'.projection _ hz').symm) rfl
  exact ⟨hz, e.symm ▸ C'.total.map_source hz',
    (congrArg C'.total.symm e).trans (C'.total.left_inv hz'),
      (C.product.fiber_change C'.product (y := (C.base s,z)) hz hz').1⟩
variable (O : Operators P)

include hs hs' in
theorem horizontal_change (v : B) :
    ∀ᶠ z in 𝓝 (0:E), (C'.data O).H (fderiv ℂ (C.σ C') (C.base s) v)
        (C'.base s,C.K C' (C.base s,z)) =
      (HarmonicMetric.base (C.K C') v + act ((C.data O).H v) (C.K C')) (C.base s,z) := by
  filter_upwards [C.germ C' hs hs'] with z hz
  obtain ⟨hy,hy',ek,h⟩ := hz
  let w := fderiv ℂ (C.σ C') (C.base s) v
  have e (p : Bool) : C'.horizontal O p w (C'.base s,C.K C' (C.base s,z)) =
      basePart (C.K C') p v (C.base s) z +
        verticalD (C.K C') (C.base s,z) (C.horizontal O p v (C.base s,z)) := by
    change readCoord (fiberComponentD B E C'.product.g
      (C'.total.symm (C'.base s,C.K C' (C.base s,z))))
        (representative P O.A O.D p _ (Linearization.baseD C'.base.symm (C'.base s) w)) = _
    have hw : Linearization.baseD C'.base.symm (C'.base s) w =
        Linearization.baseD C.base.symm (C.base s) v := C.change_direction C' hs hs' v
    rw [ek,hw]
    exact h.read _ p v (representative_projection O.A O.D p _)
  change C'.realLift O w (C'.base s,C.K C' (C.base s,z)) =
    fderiv ℝ (C.K C') (C.base s,z) (v,0) +
    fderiv ℝ (C.K C') (C.base s,z) (0,C.realLift O v (C.base s,z))
  rw [C'.realLift_eq O hy',C.realLift_eq O hy,e,e,vertical_eq h.rel,map_add]
  have hp : basePart (C.K C') true v (C.base s) z +
      basePart (C.K C') false v (C.base s) z = fderiv ℝ (C.K C') (C.base s,z) (v,0) := by
    simp only [basePart,splitC,↓reduceIte,Bool.false_eq_true,
      NzLean.ComplexGeometry.AssociatedBundle.coeff10,
      NzLean.ComplexGeometry.AssociatedBundle.coeff01,← smul_add]
    rw [sub_add_add_cancel, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [← hp]
  abel

include hs hs' in
theorem field_change (v : B) :
    ∀ᶠ z in 𝓝 (0:E),
      (C'.data O).T (fderiv ℂ (C.σ C') (C.base s) v) (C'.base s,C.K C' (C.base s,z)) =
        act ((C.data O).T v) (C.K C') (C.base s,z) ∧
      (C'.data O).U (fderiv ℂ (C.σ C') (C.base s) v) (C'.base s,C.K C' (C.base s,z)) =
        act ((C.data O).U v) (C.K C') (C.base s,z) := by
  filter_upwards [C.germ C' hs hs'] with z hz
  obtain ⟨hy,hy',ek,h⟩ := hz
  have ed : C'.direction (C'.base s) (fderiv ℂ (C.σ C') (C.base s) v) =
      C.direction (C.base s) v :=
    (C'.direction_eq hy' _).trans ((C.change_direction C' hs hs' v).trans
      (C.direction_eq hy v).symm)
  constructor
  · rw [C'.theta_eq O hy', act, C.theta_eq O hy, ek, vertical_eq h.rel]
    simp only [ed]
    exact h.vertical _
  · rw [C'.thetaBar_eq O hy', act, C.thetaBar_eq O hy, ek, vertical_eq h.rel]
    simp only [ed]
    exact h.vertical _

include hs in
theorem metric_frame (a b : P.T10 (u.map s)) :
    (C.data O).g (C.base s) 0
        (C.product.frame (C.source s hs) a) (C.product.frame (C.source s hs) b) =
      O.g (u.map s) a b := by
  classical
  have aux (x : X) (hx : x ∈ C.total.source) (e : C.total.symm (C.base s,0) = x)
      (v w : P.T10 x) :
      (C.data O).g (C.base s) 0 (C.product.frame hx v) (C.product.frame hx w) =
        O.g x v w := by
    subst x
    simp only [data, dite_eq_left (C.target hs), LinearEquiv.symm_apply_apply]
  exact aux (u.map s) (C.source s hs) (C.inverse hs) a b

include hs hs' in
theorem change_metric (a b : E) :
    (C'.data O).g (C'.base s) 0
      (fderiv ℝ (fiber (C.K C') (C.base s)) 0 a)
      (fderiv ℝ (fiber (C.K C') (C.base s)) 0 b) = (C.data O).g (C.base s) 0 a b := by
  let F := C.product.frame (x := u.map s) (C.source s hs)
  have h (z : P.T10 (u.map s)) :
      fderiv ℝ (fiber (C.K C') (C.base s)) 0 (F z) =
        C'.product.frame (C'.source s hs') z := by
    have d := (C.regular_K C' hs hs').hol.self_of_nhds
    rw [d.fderiv_restrictScalars ℝ, C.product.frame_change C'.product
      (C.source s hs) (C'.source s hs')]
    have e : C.product.c (u.map s) = (C.base s,0) := C.section_coord hs
    rw [e]
    rfl
  obtain ⟨a,rfl⟩ := F.surjective a
  obtain ⟨b,rfl⟩ := F.surjective b
  rw [h,h,C'.metric_frame hs' O]
  exact (C.metric_frame hs O a b).symm

include hs hs' in
theorem changeAt : (C.data O).ChangeAt (C'.data O) (C.σ C') (C.K C') (C.base s) := by
  refine ⟨C.base_hol C' hs hs', C.regular_K C' hs hs', C.center_K C' hs hs', ?_,?_,?_,?_⟩
  · rw [C.base_eq C' hs]
    exact C.change_metric C' hs hs' O
  · rw [C.base_eq C' hs]
    exact C.horizontal_change C' hs hs' O
  · rw [C.base_eq C' hs]
    exact fun v => (C.field_change C' hs hs' O v).mono fun _ h => h.1
  · rw [C.base_eq C' hs]
    exact fun v => (C.field_change C' hs hs' O v).mono fun _ h => h.2

/-- The base field underlying a constant coordinate vector. -/
def argument (v : B) (x : X) :=
  Linearization.baseD C.base.symm (C.base (P.f x)) v

theorem argument_eq (v : B) {y : B × E} (hy : y ∈ C.total.target) :
    C.direction y.1 v = C.argument v (C.total.symm y) := by
  have e := C.projection _ (C.total.map_target hy)
  rw [C.total.right_inv hy] at e
  rw [argument,← e]
  exact C.direction_eq hy v

include hs in
theorem argument_smooth (v : B) :
    SmoothBaseAt B E P.f (fun y => (baseBar (C.argument v y)).val) (u.map s) := by
  let a := C.argument v
  let x := u.map s
  have h : ContMDiffAt 𝓘(ℝ,B × E) IB ∞
      (fun y => chartVector ℂ B (P.f x) (P.f y) (a y)) x := by
    apply smooth_base_input (e := C.base.symm) (d := C.base) _ _ _ _ v
    · dsimp only [x]
      rw [u.right]
      exact C.product.baseAt hs
    · dsimp only [x]
      rw [u.right]
      exact C.product.invBaseAt (C.base.map_source hs)
    · dsimp only [x]
      rw [u.right]
      filter_upwards [C.base.open_source.mem_nhds hs] with y hy
      exact C.base.left_inv hy
    · dsimp only [x]
      rw [u.right]
      filter_upwards [C.base.open_source.mem_nhds hs] with y hy
      exact (C.product.invBaseAt (C.base.map_source hy)).mdifferentiableAt (by simp)
  refine ⟨P.f x,mem_chart_source _ _,h,?_⟩
  have e : (fun y => inChartD ℂ (chartAt B (P.f x)) (P.f y) (vi (baseBar (a y)).val)) =
      fun y => Complex.I • chartVector ℂ B (P.f x) (P.f y) (a y) := by
    funext y
    change inChartD ℂ (chartAt B (P.f x)) (P.f y) (Complex.I • a y) = _
    rw [map_smul]
    rfl
  change ContMDiffAt _ _ _ (fun y =>
    inChartD ℂ (chartAt B (P.f x)) (P.f y) (vi (baseBar (a y)).val)) _
  rw [e]
  let I : B →L[ℝ] B := (Complex.I • ContinuousLinearMap.id ℂ B).restrictScalars ℝ
  have di : ContMDiffAt IB IB ∞ I (chartVector ℂ B (P.f x) (P.f x) (a x)) :=
    contMDiffAt_iff_contDiffAt.mpr I.contDiff.contDiffAt
  exact di.comp x h

include hs in
/-- Derive the joint smoothness of both vertical fields from the
actual smooth germs of the almost Higgs and conjugate fields. -/
theorem smooth_fields (hb : SmoothConjugateField P O.θbar) (v : B) :
    ContDiffAt ℝ ∞ ((C.data O).T v) (C.base s,0) ∧
    ContDiffAt ℝ ∞ ((C.data O).U v) (C.base s,0) := by
  have h := C.argument_smooth hs v
  have h' : SmoothBaseAt B E P.f (fun y => incl10 (C.argument v y)) (u.map s) := by
    obtain ⟨t,ht,hr,hi⟩ := h
    refine ⟨t,ht,hr,?_⟩
    change ContMDiffAt _ _ _ (fun y => inChartD ℂ (chartAt B t) (P.f y)
      (-(Complex.I • C.argument v y))) _
    simp only [map_neg]
    exact hi.neg
  have e : C.product.c (u.map s) = (C.base s,0) := C.section_coord hs
  have ht := C.product.components_smooth
    (fun y => O.θ.field y (C.argument v y)) (x := u.map s) (C.source s hs)
    (O.θ.smooth _ _ h')
  have hu := C.product.components_smooth
    (fun y => O.θbar y (baseBar (C.argument v y))) (x := u.map s) (C.source s hs)
    (hb _ _ h)
  rw [e] at ht hu
  constructor
  · apply ht.congr_of_eventuallyEq
    filter_upwards [C.total.open_target.mem_nhds (C.target hs)] with y hy
    rw [C.theta_eq O hy,C.argument_eq v hy]
    rfl
  · apply hu.congr_of_eventuallyEq
    filter_upwards [C.total.open_target.mem_nhds (C.target hs)] with y hy
    rw [C.thetaBar_eq O hy,C.argument_eq v hy]
    rfl

end Centered

/-- An ordinary cover by section-centered product charts. There is no
prescribed transition, cocycle, or derivative on the overlaps. -/
structure CenteredCover (P : ComplexFiberBundleOver B E X S Y) (u : SmoothSection B E P.f)
    (ι : Type r) where
  chart : ι → Centered P u
  cover : ∀ s, ∃ i, s ∈ (chart i).base.source

namespace CenteredCover

variable (F : CenteredCover P u ι) (O : Centered.Operators P)

/-- Pointwise metric conditions, including the Killing-field hypothesis.
The conjugate field is smooth on the actual vertical bundle. -/
structure Conditions : Prop where
  unitary : ∀ i t, t ∈ (F.chart i).base.target → ∀ a b,
    ((F.chart i).data O).g t 0 a b = (inner ℂ a b).re
  metric : ∀ i t, t ∈ (F.chart i).base.target → ∀ v a b,
    fderiv ℝ (fun q => ((F.chart i).data O).g q 0 a b) t v +
      metricLie (((F.chart i).data O).g t) (fiber (((F.chart i).data O).H v) t) 0 a b = 0
  conjugate : SmoothConjugateField P O.θbar
  realForm : ∀ i t, t ∈ (F.chart i).base.target → ∀ v, ∃ X Y : E → E,
    fiber (((F.chart i).data O).T v) t = theta X Y ∧
    fiber (((F.chart i).data O).U v) t = thetaBar X Y ∧
    DifferentiableAt ℂ X 0 ∧ DifferentiableAt ℂ Y 0 ∧
    (∀ a b, metricLie (((F.chart i).data O).g t) X 0 a b = 0) ∧
    (∀ a b, metricLie (((F.chart i).data O).g t) Y 0 a b = 0)

variable {O} (h : F.Conditions O) (hA : RelativeLift O.A) (hD : Lifting O.D)

include h hA hD in
theorem adapted (i : ι) (t : B) (ht : t ∈ (F.chart i).base.target) :
    ((F.chart i).data O).AdaptedAt t := by
  have d := (F.chart i).regular_realLift O ((F.chart i).base.map_target ht) hA hD
  have g := (F.chart i).smooth_fields ((F.chart i).base.map_target ht) O h.conjugate
  rw [(F.chart i).base.right_inv ht] at d g
  refine ⟨h.unitary i t ht,h.metric i t ht,d,?_,?_,h.realForm i t ht⟩
  · intro v
    refine ⟨(g v).1.of_le (by simp),?_⟩
    filter_upwards [(F.chart i).base.open_target.mem_nhds ht] with w hw
    obtain ⟨X,Y,e,_,hX,hY,_⟩ := h.realForm i w hw v
    rw [e]
    exact hX.add (hY.const_smul Complex.I)
  · intro v
    refine ⟨(g v).2.of_le (by simp),?_⟩
    filter_upwards [(F.chart i).base.open_target.mem_nhds ht] with w hw
    obtain ⟨X,Y,_,e,hX,hY,_⟩ := h.realForm i w hw v
    rw [e]
    exact hX.neg.add (hY.const_smul Complex.I)

include h hA hD in
def atlas : AdaptedAtlas S ι B E where
  baseChart i := (F.chart i).base
  indexAt s := (F.cover s).choose
  covers s := (F.cover s).choose_spec
  data i := (F.chart i).data O
  adapted := F.adapted h hA hD
  change i j := (F.chart i).K (F.chart j)
  overlap i j s hi hj := (F.chart i).changeAt (F.chart j) hi hj O
  identity i s hi := by
    filter_upwards [((F.chart i).germ (F.chart i) hi hi)] with z h
    exact congrArg Prod.snd ((F.chart i).total.right_inv h.1)
  cocycle i j k s hi hj _ := by
    filter_upwards [((F.chart i).germ (F.chart j) hi hj)] with z h
    exact congrArg (F.chart k).product.g h.2.2.1.symm

def realization : Realization P u (F.atlas h hA hD) where
  chart i := (F.chart i).toAdapted
  base _ := rfl
  source i := (F.chart i).source
  center i := (F.chart i).zero
  transition _ _ _ _ _ := Eventually.of_forall fun _ => rfl

theorem smooth : (F.atlas h hA hD).Smooth where
  base i := (F.chart i).real
  change i j x hi hj := by
    have d := (F.chart i).product.transition_smooth (F.chart j).product
      (x := u.map x) ((F.chart i).source _ hi) ((F.chart j).source _ hj)
    have e : (F.chart i).product.c (u.map x) = ((F.chart i).base x,0) :=
      (F.chart i).section_coord hi
    rw [e] at d
    exact d

theorem higgsFlat {K : RealConnection B E P.f}
    (hK : IsTotalConnection P O.A O.D O.θ O.θbar K)
    (hu : IsHiggsSection P u O.D O.θ) (hf : IsFlat u K) :
    (F.atlas h hA hD).HiggsFlat := by
  intro i t ht
  have d := (F.chart i).higgsFlat O ((F.chart i).base.map_target ht) hK hu hf
  rwa [(F.chart i).base.right_inv ht] at d

theorem frame_agree {i : ι} {s : S} (hi : s ∈ (F.chart i).base.source)
    (a : P.T10 (u.map s)) :
    (F.realization h hA hD).frameEquiv (i := i) (s := s) hi a =
      (F.chart i).product.frame ((F.chart i).source s hi) a := by
  let C := F.chart i
  change fiberD C.total (u.map s) (vr a.val) =
    readCoord (fiberComponentD B E C.product.g (u.map s)) a.val
  obtain ⟨b,hb⟩ := (verticalGraphs P _ _).1.mp a.property
  rw [hb]
  exact (C.product.coordinate_graph (C.source s hi) b).symm

/-- The real part of the Hermitian metric on the descended bundle is
precisely the given relative metric evaluated along the section. -/
theorem pullback_metric (s : S) (a b : P.T10 (u.map s)) :
    let R := F.realization h hA hD
    (inner ℂ (show E from R.pullbackEquiv s a) (show E from R.pullbackEquiv s b)).re =
      O.g (u.map s) a b := by
  let i := (F.atlas h hA hD).indexAt s
  have hi : s ∈ (F.chart i).base.source := (F.atlas h hA hD).covers s
  change (inner ℂ ((F.realization h hA hD).frameEquiv (i := i) (s := s) hi a)
    ((F.realization h hA hD).frameEquiv (i := i) (s := s) hi b)).re = _
  rw [F.frame_agree h hA hD hi, F.frame_agree h hA hD hi,
    ← h.unitary i _ ((F.chart i).base.map_source hi)]
  exact (F.chart i).metric_frame hi O a b

local instance completeModel : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

/-- The smooth harmonic bundle on the pullback vertical tangent, from
the original Higgs and flat section equations and the nonlinear curvature
and pseudocurvature equations. -/
theorem harmonic {K : RealConnection B E P.f}
    (hK : IsTotalConnection P O.A O.D O.θ O.θbar K)
    (hu : IsHiggsSection P u O.D O.θ) (hf : IsFlat u K)
    (hF : ∀ i t, t ∈ (F.chart i).base.target → ∀ v w,
      ∀ᶠ z in 𝓝 (0:E), curvature ((F.chart i).data O).flatLift v w (t,z) = 0)
    (hG : ∀ i t, t ∈ (F.chart i).base.target →
      HiggsAt (part01 ((F.chart i).data O).H) ((F.chart i).data O).T t) :
    let A := F.atlas h hA hD
    ContMDiffVectorBundle ∞ E A.realBundle.Fiber IB ∧ A.LinearHarmonic := by
  let A := F.atlas h hA hD
  exact ⟨A.smooth_bundle (F.smooth h hA hD),
    A.hE_harmonic (F.higgsFlat h hA hD hK hu hf) (fun i t ht => ⟨hF i t ht,hG i t ht⟩)⟩

end CenteredCover

end NonlinearBKNMorphism.HarmonicMetric
