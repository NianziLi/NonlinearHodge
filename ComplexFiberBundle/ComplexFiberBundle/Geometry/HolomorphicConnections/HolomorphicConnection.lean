import ComplexFiberBundle.Geometry.HiggsBundles.HiggsMorphisms
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilGroupCurve
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Tactic.Abel

/-!
Li–Sheng, Nonlinear Riemann-Hilbert correspondence, arXiv:2602.13838v3,
Introduction, Definition 1.1, line 266.

A connection is a holomorphic right inverse of the differential of the
holomorphic submersion. We present the curvature morphism out of the
exterior square by its alternating complex-bilinear maps into the kernel
of that differential. The formula on arbitrary local holomorphic fields
and the chart criterion for flatness are proved below.
-/

noncomputable section

open Filter VectorField
open NonlinearHodge NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.ComplexGeometry.Definition11

universe u

abbrev cModel (M : ComplexManifold.{u}) := 𝓘(ℂ,M.model)

abbrev cChart (M : ComplexManifold.{u}) (a : M.carrier) :=
  chartAt M.model a

/-- The underlying model vector of a tangent vector. Keeping this map
explicit makes all coordinate identities equations in the model space. -/
def asModel (M : ComplexManifold.{u}) (p : M.carrier)
    (v : TangentSpace (cModel M) p) : M.model := v

section Calculus

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem smoothGerm [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {g : E → F} {x : E}
    (h : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ g z) :
    ContDiffAt ℂ ω g x := by
  let _ := NormedSpace.restrictScalars ℝ ℂ E
  let _ := NormedSpace.restrictScalars ℝ ℂ F
  let _ := FiniteDimensional.completeSpace ℂ E
  let _ := FiniteDimensional.completeSpace ℂ F
  have h' : {z | DifferentiableAt ℂ g z} ∈ 𝓝 x := h
  obtain ⟨U,hU,oU,hx⟩ := mem_nhds_iff.mp h'
  have hd : DifferentiableOn ℂ g U := by
    intro z hz
    exact (show DifferentiableAt ℂ g z from hU hz).differentiableWithinAt
  exact ((MultiComplexRegularity.differentiableOn_analyticOnNhd oU hd).contDiffOn
    oU.uniqueDiffOn).contDiffAt (oU.mem_nhds hx)

/-- Differentiating the two projection identities gives identical
second derivative terms, which cancel by symmetry. -/
private theorem projectCalc {q : E → F} {x : E} (hq : ContDiffAt ℂ ω q x)
    {a b : E → E} {u v : F → F}
    (ha : DifferentiableAt ℂ a x) (hb : DifferentiableAt ℂ b x)
    (hu : DifferentiableAt ℂ u (q x)) (hv : DifferentiableAt ℂ v (q x))
    (ra : ∀ᶠ y in 𝓝 x, fderiv ℂ q y (a y) = u (q y))
    (rb : ∀ᶠ y in 𝓝 x, fderiv ℂ q y (b y) = v (q y)) :
    fderiv ℂ q x (lieBracket ℂ a b x) = lieBracket ℂ u v (q x) := by
  have hq1 : ContDiffAt ℂ 1 q x := hq.of_le le_top
  have hq' := (hq.fderiv_right (m := 1) le_top).differentiableAt (by simp)
  have deriv {c : E → E} {w : F → F} (hc : DifferentiableAt ℂ c x)
      (hw : DifferentiableAt ℂ w (q x))
      (r : ∀ᶠ y in 𝓝 x, fderiv ℂ q y (c y) = w (q y)) (z : E) :
      fderiv ℂ q x (fderiv ℂ c x z) + fderiv ℂ (fderiv ℂ q) x z (c x) =
        fderiv ℂ w (q x) (fderiv ℂ q x z) := by
    have he : (fun y => fderiv ℂ q y (c y)) =ᶠ[𝓝 x] w ∘ q := r
    have hd := (hq'.hasFDerivAt.clm_apply hc.hasFDerivAt).fderiv.symm.trans
      (he.fderiv_eq (𝕜 := ℂ))
    rw [fderiv_comp x hw (hq1.differentiableAt (by simp))] at hd
    exact DFunLike.congr_fun hd z
  have h := deriv hb hv rb (a x)
  have h' := deriv ha hu ra (b x)
  rw [ra.self_of_nhds, (hq.isSymmSndFDerivAt (by simp)).eq (a x) (b x)] at h
  rw [rb.self_of_nhds] at h'
  simp only [lieBracket_eq, map_sub, ← h, ← h', add_sub_add_right_eq_sub]

private theorem lie_congr {x : E} {a b a' b' : E → E}
    (ha : a =ᶠ[𝓝 x] a') (hb : b =ᶠ[𝓝 x] b') :
    lieBracket ℂ a b x = lieBracket ℂ a' b' x := by
  have ha' : ∀ᶠ y in 𝓝 x, a y = a' y := ha
  have hb' : ∀ᶠ y in 𝓝 x, b y = b' y := hb
  simp only [lieBracket_eq, ha.fderiv_eq (𝕜 := ℂ), hb.fderiv_eq (𝕜 := ℂ),
    ha'.self_of_nhds, hb'.self_of_nhds]

/-- Alternating part of the derivative of the horizontal lift matrix. -/
private def skewLift (L : E → F →L[ℂ] E) (z : E) :
    F →L[ℂ] F →L[ℂ] E :=
  let T : F →L[ℂ] F →L[ℂ] E := (fderiv ℂ L z).comp (L z)
  T - T.flip

private theorem skew_apply (L : E → F →L[ℂ] E) (z : E) (a b : F) :
    skewLift L z a b =
      fderiv ℂ L z (L z a) b - fderiv ℂ L z (L z b) a := rfl

/-- The product rule cancels both derivatives of the base fields.
Consequently the bracket difference depends only on their values. -/
private theorem defectCalc {q : E → F} {L : E → F →L[ℂ] E} {z : E}
    (hq : DifferentiableAt ℂ q z) (hL : DifferentiableAt ℂ L z)
    (proj : ∀ t : F, fderiv ℂ q z (L z t) = t)
    {u v : F → F} (hu : DifferentiableAt ℂ u (q z))
    (hv : DifferentiableAt ℂ v (q z)) :
    lieBracket ℂ (fun y => L y (u (q y))) (fun y => L y (v (q y))) z -
      L z (lieBracket ℂ u v (q z)) = skewLift L z (u (q z)) (v (q z)) := by
  have dd (w : F → F) (hw : DifferentiableAt ℂ w (q z)) (t : E) :
      fderiv ℂ (fun y => L y (w (q y))) z t =
        L z (fderiv ℂ w (q z) (fderiv ℂ q z t)) + fderiv ℂ L z t (w (q z)) := by
    exact DFunLike.congr_fun
      (hL.hasFDerivAt.clm_apply (hw.hasFDerivAt.comp z hq.hasFDerivAt)).fderiv t
  simp only [lieBracket_eq, skew_apply, dd v hv, dd u hu, proj, map_sub]
  abel

end Calculus

private def mat (M N : ComplexManifold.{u})
    {P : Type*} [TopologicalSpace P] [ChartedSpace M.model P]
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace N.model Q]
    (g : P → Q) (p : P) : M.model →L[ℂ] N.model :=
  mfderiv (cModel M) (cModel N) g p

/-- Differential of the chart at a point of its source. -/
def frame (M : ComplexManifold.{u}) (a p : M.carrier) :
    M.model →L[ℂ] M.model := mat M M (cChart M a) p

/-- Differential of the inverse chart at the coordinates of the point. -/
def unframe (M : ComplexManifold.{u}) (a p : M.carrier) :
    M.model →L[ℂ] M.model := mat M M (cChart M a).symm (cChart M a p)

private theorem unframe_frame (M : ComplexManifold.{u}) (a p : M.carrier)
    (hp : p ∈ (cChart M a).source) (t : M.model) :
    unframe M a p (frame M a p t) = t := by
  have he : (cChart M a).MDifferentiable (cModel M) (cModel M) :=
    mdifferentiable_chart a
  exact DFunLike.congr_fun (he.symm_comp_deriv hp)
    (show TangentSpace (cModel M) p from t)

private theorem frame_injective (M : ComplexManifold.{u}) (a p : M.carrier)
    (hp : p ∈ (cChart M a).source) : Function.Injective (frame M a p) := by
  intro s t h
  exact ((unframe_frame M a p hp s).symm.trans
    (congrArg (unframe M a p) h)).trans (unframe_frame M a p hp t)

private theorem frame_unframe (M : ComplexManifold.{u}) (a p : M.carrier)
    (hp : p ∈ (cChart M a).source) (t : M.model) :
    frame M a p (unframe M a p t) = t := by
  have he : (cChart M a).MDifferentiable (cModel M) (cModel M) :=
    mdifferentiable_chart a
  obtain ⟨z,hz⟩ := (he.mfderiv hp).surjective
    (show TangentSpace (cModel M) (cChart M a p) from t)
  have h : frame M a p (asModel M p z) = t := hz
  rw [← h, unframe_frame M a p hp]

private theorem mat_id (M : ComplexManifold.{u}) (p : M.carrier) (t : M.model) :
    mat M M (id : M.carrier → M.carrier) p t = t := by
  have h : mfderiv (cModel M) (cModel M) (id : M.carrier → M.carrier) p =
      ContinuousLinearMap.id ℂ (TangentSpace (cModel M) p) := by
    rw [mfderiv_id]
  exact DFunLike.congr_fun h (show TangentSpace (cModel M) p from t)

private theorem id_hol (M : ComplexManifold.{u}) :
    MDifferentiable (cModel M) (cModel M) (id : M.carrier → M.carrier) := by
  apply mdifferentiable_id

private theorem in_chart (M : ComplexManifold.{u}) (a p : M.carrier)
    (hp : p ∈ (cChart M a).source) {P : M.model → Prop}
    (h : ∀ᶠ y in 𝓝 p, P (cChart M a y)) :
    ∀ᶠ z in 𝓝 (cChart M a p), P z := by
  let e := cChart M a
  have h0 : e p ∈ e.target := e.map_source hp
  have h1 : Tendsto e.symm (𝓝 (e p)) (𝓝 (e.symm (e p))) :=
    e.symm.continuousAt h0
  rw [e.left_inv hp] at h1
  filter_upwards [e.open_target.mem_nhds h0, h1.eventually h] with z hz hP
  change P (e (e.symm z)) at hP
  rwa [e.right_inv hz] at hP

private theorem eq_in_chart (M : ComplexManifold.{u}) (a p : M.carrier)
    (hp : p ∈ (cChart M a).source) {G : Type*} {A B : M.model → G}
    (h : ∀ᶠ y in 𝓝 p, A (cChart M a y) = B (cChart M a y)) :
    A =ᶠ[𝓝 (cChart M a p)] B :=
  in_chart M a p hp (P := fun z => A z = B z) h

private def localMap (M N : ComplexManifold.{u}) (g : M.carrier → N.carrier)
    (a : M.carrier) (b : N.carrier) : M.model → N.model :=
  (cChart N b ∘ g) ∘ (cChart M a).symm

private theorem localMap_at (M N : ComplexManifold.{u})
    (g : M.carrier → N.carrier) (a : M.carrier) (b : N.carrier)
    (x : M.carrier) (ha : x ∈ (cChart M a).source) :
    localMap M N g a b (cChart M a x) = cChart N b (g x) := by
  simp only [localMap, Function.comp_apply, (cChart M a).left_inv ha]

private theorem nearCharts (M N : ComplexManifold.{u})
    (g : M.carrier → N.carrier) (hg : MDifferentiable (cModel M) (cModel N) g)
    (a : M.carrier) (b : N.carrier) (x : M.carrier)
    (ha : x ∈ (cChart M a).source) (hb : g x ∈ (cChart N b).source) :
    ∀ᶠ y in 𝓝 x, y ∈ (cChart M a).source ∧ g y ∈ (cChart N b).source := by
  have o : IsOpen ((cChart M a).source ∩ g ⁻¹' (cChart N b).source) :=
    (cChart M a).open_source.inter ((cChart N b).open_source.preimage hg.continuous)
  exact o.mem_nhds (show x ∈ (cChart M a).source ∩ g ⁻¹' (cChart N b).source from
    ⟨ha,hb⟩)

private theorem localMap_hasFDeriv (M N : ComplexManifold.{u})
    (g : M.carrier → N.carrier) (hg : MDifferentiable (cModel M) (cModel N) g)
    (a : M.carrier) (b : N.carrier) (x : M.carrier)
    (ha : x ∈ (cChart M a).source) (hb : g x ∈ (cChart N b).source) :
    HasFDerivAt (localMap M N g a b)
      (((frame N b (g x)).comp (mat M N g x)).comp (unframe M a x))
      (cChart M a x) := by
  let e := cChart M a
  let k := cChart N b
  have he : e.MDifferentiable (cModel M) (cModel M) := mdifferentiable_chart a
  have hk : k.MDifferentiable (cModel N) (cModel N) := mdifferentiable_chart b
  have d1 : MDifferentiableAt (cModel M) (cModel M) e.symm (e x) :=
    he.symm.1.mdifferentiableAt (e.open_target.mem_nhds (e.map_source ha))
  have d2 := hg (e.symm (e x))
  have hkb : g (e.symm (e x)) ∈ k.source := by
    rw [e.left_inv ha]
    exact hb
  have d3 : MDifferentiableAt (cModel N) (cModel N) k (g (e.symm (e x))) :=
    hk.1.mdifferentiableAt (k.open_source.mem_nhds hkb)
  have dc : MDifferentiableAt (cModel M) (cModel N) (k ∘ g) (e.symm (e x)) :=
    d3.comp (e.symm (e x)) d2
  have dl : MDifferentiableAt (cModel M) (cModel N) ((k ∘ g) ∘ e.symm) (e x) :=
    dc.comp (e x) d1
  have m1 : mat M N ((k ∘ g) ∘ e.symm) (e x) =
      (mat M N (k ∘ g) (e.symm (e x))).comp (unframe M a x) :=
    mfderiv_comp (e x) dc d1
  have m2 : mat M N (k ∘ g) (e.symm (e x)) =
      (frame N b (g (e.symm (e x)))).comp (mat M N g (e.symm (e x))) :=
    mfderiv_comp (e.symm (e x)) d3 d2
  rw [m2, e.left_inv ha] at m1
  have hd : HasFDerivAt ((k ∘ g) ∘ e.symm)
      (mat M N ((k ∘ g) ∘ e.symm) (e x)) (e x) := by
    simpa [mat, cModel, writtenInExtChartAt, mfld_simps] using! dl.hasMFDerivAt.2
  rw [m1] at hd
  exact hd

private theorem localMap_frame (M N : ComplexManifold.{u})
    (g : M.carrier → N.carrier) (hg : MDifferentiable (cModel M) (cModel N) g)
    (a : M.carrier) (b : N.carrier) (x : M.carrier)
    (ha : x ∈ (cChart M a).source) (hb : g x ∈ (cChart N b).source)
    (t : M.model) :
    fderiv ℂ (localMap M N g a b) (cChart M a x) (frame M a x t) =
      frame N b (g x) (mat M N g x t) := by
  rw [(localMap_hasFDeriv M N g hg a b x ha hb).fderiv]
  change frame N b (g x) (mat M N g x (unframe M a x (frame M a x t))) = _
  rw [unframe_frame M a x ha]

private theorem localMap_smooth (M N : ComplexManifold.{u})
    (g : M.carrier → N.carrier) (hg : MDifferentiable (cModel M) (cModel N) g)
    (a : M.carrier) (b : N.carrier) (x : M.carrier)
    (ha : x ∈ (cChart M a).source) (hb : g x ∈ (cChart N b).source) :
    ContDiffAt ℂ ω (localMap M N g a b) (cChart M a x) := by
  apply smoothGerm
  apply in_chart M a x ha
  filter_upwards [nearCharts M N g hg a b x ha hb] with y hy
  exact (localMap_hasFDeriv M N g hg a b y hy.1 hy.2).differentiableAt

/-- Components of the actual tangent field in a holomorphic chart. -/
def component (M : ComplexManifold.{u}) (a : M.carrier)
    (v : HiggsMorphisms.Field M) : M.model → M.model :=
  mpullbackWithin (cModel M) (cModel M) (cChart M a).symm v Set.univ

private theorem component_at (M : ComplexManifold.{u}) (a : M.carrier)
    (v : HiggsMorphisms.Field M) (p : M.carrier)
    (hp : p ∈ (cChart M a).source) :
    component M a v (cChart M a p) = frame M a p (asModel M p (v p)) := by
  let e := cChart M a
  have he : e.MDifferentiable (cModel M) (cModel M) := mdifferentiable_chart a
  have inv : (mfderiv (cModel M) (cModel M) e.symm (e p)).IsInvertible :=
    ⟨he.symm.mfderiv (e.map_source hp), rfl⟩
  have h : (mfderivWithin (cModel M) (cModel M) e.symm Set.univ (e p)).inverse
      (v (e.symm (e p))) = mfderiv (cModel M) (cModel M) e p (v p) := by
    rw [mfderivWithin_univ]
    apply inv.inverse_apply_eq.mpr
    have h1 := congrArg (fun y => asModel M y (v y)) (e.left_inv hp)
    exact h1.trans (unframe_frame M a p hp (asModel M p (v p))).symm
  exact h

/-- Mathlib's manifold Lie bracket in its defining centered chart. -/
private theorem bracket_center (M : ComplexManifold.{u})
    (u v : HiggsMorphisms.Field M) (p : M.carrier) :
    frame M p p (asModel M p (mlieBracket (cModel M) u v p)) =
      lieBracket ℂ (component M p u) (component M p v) (cChart M p p) := by
  let e := cChart M p
  have he : e.MDifferentiable (cModel M) (cModel M) := mdifferentiable_chart p
  have hp : p ∈ e.source := mem_chart_source M.model p
  have inv : (mfderiv (cModel M) (cModel M) e p).IsInvertible :=
    ⟨he.mfderiv hp, rfl⟩
  have hr : Set.range (cModel M) = (Set.univ : Set M.model) := by
    apply Set.eq_univ_of_forall
    intro z
    exact ⟨z,rfl⟩
  have hb : lieBracket ℂ (component M p u) (component M p v) (e p) =
      lieBracketWithin ℂ (component M p u) (component M p v) Set.univ (e p) := by
    rw [lieBracketWithin_univ]
  let br : M.model := lieBracket ℂ (component M p u) (component M p v) (e p)
  have h : (mfderiv (cModel M) (cModel M) e p).inverse br =
      mlieBracket (cModel M) u v p := by
    simp only [mlieBracket, mlieBracketWithin_apply, hr, Set.preimage_univ,
      Set.inter_univ] <;>
      exact congrArg (fun z : M.model =>
        (mfderiv (cModel M) (cModel M) e p).inverse z) hb
  exact (inv.inverse_apply_eq.mp h).symm

/-- Holomorphicity on an open set is complex differentiability of the
local coefficient functions. Values outside the open set are immaterial. -/
def HolomorphicFieldOn (M : ComplexManifold.{u}) (U : Set M.carrier)
    (v : HiggsMorphisms.Field M) : Prop :=
  ∀ p ∈ U, ∀ a : M.carrier, p ∈ (cChart M a).source →
    DifferentiableAt ℂ (component M a v) (cChart M a p)

private theorem zeroFieldOn (M : ComplexManifold.{u}) (U : Set M.carrier) :
    HolomorphicFieldOn M U (fun _ => 0) := by
  intro p _ a ha
  have hd : DifferentiableAt ℂ (fun _ : M.model => (0 : M.model))
      (cChart M a p) := by apply differentiableAt_const
  apply hd.congr_of_eventuallyEq
  apply eq_in_chart M a p ha
  filter_upwards [(cChart M a).open_source.mem_nhds ha] with y hy
  rw [component_at M a (fun _ => 0) y hy]
  exact (frame M a y).map_zero

/-- Every tangent vector extends to a holomorphic field on a chart
neighborhood. Its coefficients in another chart are obtained by
differentiating the holomorphic change of coordinates. -/
private theorem localFieldThrough (M : ComplexManifold.{u}) (p : M.carrier)
    (b : TangentSpace (cModel M) p) :
    ∃ v : HiggsMorphisms.Field M,
      HolomorphicFieldOn M (cChart M p).source v ∧ v p = b := by
  let c := frame M p p (asModel M p b)
  let v : HiggsMorphisms.Field M := fun y => unframe M p y c
  have hv : v p = b :=
    unframe_frame M p p (mem_chart_source M.model p) (asModel M p b)
  refine ⟨v, ?_, hv⟩
  intro x hxp a hxa
  let s := localMap M M id a p
  let t := localMap M M id p a
  have ds : DifferentiableAt ℂ s (cChart M a x) :=
    (localMap_hasFDeriv M M id (id_hol M) a p x hxa hxp).differentiableAt
  have hs : s (cChart M a x) = cChart M p x := localMap_at M M id a p x hxa
  have ht : ContDiffAt ℂ ω t (s (cChart M a x)) := by
    rw [hs]
    exact localMap_smooth M M id (id_hol M) p a x hxp hxa
  have dt := (ht.fderiv_right (m := 1) le_top).differentiableAt (by simp)
  have dc : DifferentiableAt ℂ (fun _ : M.model => c) (cChart M a x) := by
    apply differentiableAt_const
  have hd : DifferentiableAt ℂ (fun z => fderiv ℂ t (s z) c) (cChart M a x) :=
    ((dt.comp (cChart M a x) ds).hasFDerivAt.clm_apply dc.hasFDerivAt).differentiableAt
  apply hd.congr_of_eventuallyEq
  apply eq_in_chart M a x hxa
  filter_upwards [(cChart M p).open_source.mem_nhds hxp,
    (cChart M a).open_source.mem_nhds hxa] with y hyp hya
  have hs' : s (cChart M a y) = cChart M p y := localMap_at M M id a p y hya
  have dt' : fderiv ℂ t (cChart M p y) =
      ((frame M a y).comp (mat M M (id : M.carrier → M.carrier) y)).comp
        (unframe M p y) :=
    (localMap_hasFDeriv M M id (id_hol M) p a y hyp hya).fderiv
  simp only [component_at M a v y hya, hs', dt', ContinuousLinearMap.comp_apply,
    mat_id] <;> rfl

private theorem projectedComponent (M N : ComplexManifold.{u})
    (g : M.carrier → N.carrier) (hg : MDifferentiable (cModel M) (cModel N) g)
    (a : M.carrier) (b : N.carrier) (x : M.carrier)
    (ha : x ∈ (cChart M a).source) (hb : g x ∈ (cChart N b).source)
    (A : HiggsMorphisms.Field M) (u : HiggsMorphisms.Field N)
    (r : ∀ y, mat M N g y (asModel M y (A y)) = asModel N (g y) (u (g y))) :
    ∀ᶠ z in 𝓝 (cChart M a x),
      fderiv ℂ (localMap M N g a b) z (component M a A z) =
        component N b u (localMap M N g a b z) := by
  apply in_chart M a x ha
  filter_upwards [nearCharts M N g hg a b x ha hb] with y hy
  rw [component_at M a A y hy.1, localMap_frame M N g hg a b y hy.1 hy.2,
    r y, localMap_at M N g a b y hy.1, component_at N b u (g y) hy.2]

/-- Naturality of the Lie bracket under a holomorphic map for related
fields. Taking the identity map gives the change of chart formula. -/
private theorem projectToChart (M N : ComplexManifold.{u})
    (g : M.carrier → N.carrier) (hg : MDifferentiable (cModel M) (cModel N) g)
    (x : M.carrier) (b : N.carrier) (hb : g x ∈ (cChart N b).source)
    (A B : HiggsMorphisms.Field M) (u v : HiggsMorphisms.Field N)
    (da : DifferentiableAt ℂ (component M x A) (cChart M x x))
    (db : DifferentiableAt ℂ (component M x B) (cChart M x x))
    (du : DifferentiableAt ℂ (component N b u) (cChart N b (g x)))
    (dv : DifferentiableAt ℂ (component N b v) (cChart N b (g x)))
    (ra : ∀ y, mat M N g y (asModel M y (A y)) = asModel N (g y) (u (g y)))
    (rb : ∀ y, mat M N g y (asModel M y (B y)) = asModel N (g y) (v (g y))) :
    frame N b (g x) (mat M N g x (asModel M x (mlieBracket (cModel M) A B x))) =
      lieBracket ℂ (component N b u) (component N b v) (cChart N b (g x)) := by
  have hx : x ∈ (cChart M x).source := mem_chart_source M.model x
  have h0 := localMap_at M N g x b x hx
  rw [← h0] at du dv
  have h := projectCalc (localMap_smooth M N g hg x b x hx hb) da db du dv
    (projectedComponent M N g hg x b x hx hb A u ra)
    (projectedComponent M N g hg x b x hx hb B v rb)
  rw [← bracket_center M A B x, localMap_frame M N g hg x b x hx hb, h0] at h
  exact h

private theorem bracket_in_frame (M : ComplexManifold.{u}) {U : Set M.carrier}
    {u v : HiggsMorphisms.Field M}
    (hu : HolomorphicFieldOn M U u) (hv : HolomorphicFieldOn M U v)
    (x : M.carrier) (hx : x ∈ U) (a : M.carrier) (ha : x ∈ (cChart M a).source) :
    frame M a x (asModel M x (mlieBracket (cModel M) u v x)) =
      lieBracket ℂ (component M a u) (component M a v) (cChart M a x) := by
  have h0 : x ∈ (cChart M x).source := mem_chart_source M.model x
  have r (w : HiggsMorphisms.Field M) (y : M.carrier) :
      mat M M (id : M.carrier → M.carrier) y (asModel M y (w y)) =
        asModel M (id y) (w (id y)) := mat_id M y (asModel M y (w y))
  have h := projectToChart M M id (id_hol M) x a ha u v u v
    (hu x hx x h0) (hv x hx x h0) (hu x hx a ha) (hv x hx a ha) (r u) (r v)
  rw [mat_id M] at h
  exact h

private theorem bracket_hol (M : ComplexManifold.{u}) {U : Set M.carrier}
    (oU : IsOpen U) {u v : HiggsMorphisms.Field M}
    (hu : HolomorphicFieldOn M U u) (hv : HolomorphicFieldOn M U v) :
    HolomorphicFieldOn M U (mlieBracket (cModel M) u v) := by
  intro x hx a ha
  have reg (w : HiggsMorphisms.Field M) (hw : HolomorphicFieldOn M U w) :
      DifferentiableAt ℂ (fderiv ℂ (component M a w)) (cChart M a x) := by
    have hh : ContDiffAt ℂ ω (component M a w) (cChart M a x) := by
      apply smoothGerm
      apply in_chart M a x ha
      filter_upwards [oU.mem_nhds hx, (cChart M a).open_source.mem_nhds ha] with y hy hya
      exact hw y hy a hya
    exact (hh.fderiv_right (m := 1) le_top).differentiableAt (by simp)
  have hd : DifferentiableAt ℂ (fun z =>
      fderiv ℂ (component M a v) z (component M a u z) -
      fderiv ℂ (component M a u) z (component M a v z)) (cChart M a x) :=
    ((reg v hv).hasFDerivAt.clm_apply (hu x hx a ha).hasFDerivAt).differentiableAt.sub
      ((reg u hu).hasFDerivAt.clm_apply (hv x hx a ha).hasFDerivAt).differentiableAt
  apply hd.congr_of_eventuallyEq
  apply eq_in_chart M a x ha
  filter_upwards [oU.mem_nhds hx, (cChart M a).open_source.mem_nhds ha] with y hy hya
  simp only [component_at M a (mlieBracket (cModel M) u v) y hya,
    bracket_in_frame M hu hv y hy a hya, lieBracket_eq]

private theorem hol_of_sub (M : ComplexManifold.{u}) {U : Set M.carrier}
    (oU : IsOpen U) {u v w : HiggsMorphisms.Field M}
    (hu : HolomorphicFieldOn M U u) (hv : HolomorphicFieldOn M U v)
    (hw : ∀ p ∈ U, asModel M p (w p) =
      asModel M p (u p) - asModel M p (v p)) : HolomorphicFieldOn M U w := by
  intro x hx a ha
  have hd : DifferentiableAt ℂ
      (fun z => component M a u z - component M a v z) (cChart M a x) :=
    (hu x hx a ha).sub (hv x hx a ha)
  apply hd.congr_of_eventuallyEq
  apply eq_in_chart M a x ha
  filter_upwards [oU.mem_nhds hx, (cChart M a).open_source.mem_nhds ha] with y hy hya
  rw [component_at M a w y hya, component_at M a u y hya,
    component_at M a v y hya, hw y hy, map_sub]

variable {X S : ComplexManifold.{u}}

/-- Fiberwise complex-linear maps from the pullback of TS to TX. -/
abbrev Lift (f : ComplexManifold.HolomorphicMap X S) :=
  (x : X.carrier) → TangentSpace (cModel S) (f x) →L[ℂ] TangentSpace (cModel X) x

private def liftMatrix (f : ComplexManifold.HolomorphicMap X S) (l : Lift f)
    (x : X.carrier) : S.model →L[ℂ] X.model := l x

/-- The matrix of a lift in the source and target tangent frames. -/
def localLift (f : ComplexManifold.HolomorphicMap X S) (l : Lift f)
    (a : X.carrier) (b : S.carrier) (z : X.model) : S.model →L[ℂ] X.model :=
  let x := (cChart X a).symm z
  (frame X a x).comp ((liftMatrix f l x).comp (unframe S b (f x)))

/-- Li–Sheng, Definition 1.1. A holomorphic splitting of the tangent
sequence of a holomorphic submersion. The right inverse identity is
fiberwise, and holomorphicity is tested in the actual tangent frames. -/
structure HolomorphicConnection (f : ComplexManifold.HolomorphicMap X S)
    (hf : ∀ x : X.carrier,
      Function.Surjective (mfderiv (cModel X) (cModel S) f x)) where
  lift : Lift f
  right_inverse (x : X.carrier) (t : TangentSpace (cModel S) (f x)) :
    mfderiv (cModel X) (cModel S) f x (lift x t) = t
  holomorphic (a : X.carrier) (b : S.carrier) (x : X.carrier)
      (ha : x ∈ (cChart X a).source) (hb : f x ∈ (cChart S b).source) :
    DifferentiableAt ℂ (localLift f lift a b) (cChart X a x)

namespace HolomorphicConnection

variable {f : ComplexManifold.HolomorphicMap X S}
  {hf : ∀ x : X.carrier,
    Function.Surjective (mfderiv (cModel X) (cModel S) f x)}

/-- The relative tangent space is the kernel of the differential. -/
abbrev Vertical (g : ComplexManifold.HolomorphicMap X S) (x : X.carrier) :=
  ↥(LinearMap.ker (mfderiv (cModel X) (cModel S) g x).toLinearMap)

abbrev VerticalBilinear (g : ComplexManifold.HolomorphicMap X S) :=
  (x : X.carrier) → TangentSpace (cModel S) (g x) →ₗ[ℂ]
    TangentSpace (cModel S) (g x) →ₗ[ℂ] Vertical g x

/-- A morphism from the pulled-back exterior square to the relative
tangent bundle, expressed by its alternating complex-bilinear maps.
Holomorphicity is tested on pullbacks of local holomorphic fields.
These tests include the local frames constructed above. -/
abbrev HolomorphicVerticalTwoForm (g : ComplexManifold.HolomorphicMap X S) :=
  { F : VerticalBilinear g //
    (∀ (x : X.carrier) (a : TangentSpace (cModel S) (g x)), F x a a = 0) ∧
    ∀ U : Set S.carrier, IsOpen U → ∀ u v : HiggsMorphisms.Field S,
      HolomorphicFieldOn S U u → HolomorphicFieldOn S U v →
      HolomorphicFieldOn X (g ⁻¹' U)
        (fun x => (F x (u (g x)) (v (g x))).val) }

def zeroForm (g : ComplexManifold.HolomorphicMap X S) :
    HolomorphicVerticalTwoForm g := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro x a
    rfl
  · intro U _ u v _ _
    exact zeroFieldOn X (g ⁻¹' U)

variable (D : HolomorphicConnection f hf)

/-- Horizontal lift of a base vector field. -/
def horizontal (v : HiggsMorphisms.Field S) : HiggsMorphisms.Field X :=
  fun x => D.lift x (v (f x))

private theorem horizontal_value (v : HiggsMorphisms.Field S) (x : X.carrier) :
    asModel X x (D.horizontal v x) =
      liftMatrix f D.lift x (asModel S (f x) (v (f x))) := rfl

private theorem localLift_at (a : X.carrier) (b : S.carrier) (x : X.carrier)
    (ha : x ∈ (cChart X a).source) (w : S.model) :
    localLift f D.lift a b (cChart X a x) w =
      frame X a x (liftMatrix f D.lift x (unframe S b (f x) w)) := by
  simp only [localLift, (cChart X a).left_inv ha, ContinuousLinearMap.comp_apply]

private theorem localLift_frame (a : X.carrier) (b : S.carrier) (x : X.carrier)
    (ha : x ∈ (cChart X a).source) (hb : f x ∈ (cChart S b).source)
    (t : S.model) :
    localLift f D.lift a b (cChart X a x) (frame S b (f x) t) =
      frame X a x (liftMatrix f D.lift x t) := by
  rw [D.localLift_at a b x ha, unframe_frame S b (f x) hb]

private theorem local_right_inverse (a : X.carrier) (b : S.carrier) (x : X.carrier)
    (ha : x ∈ (cChart X a).source) (hb : f x ∈ (cChart S b).source)
    (w : S.model) :
    fderiv ℂ (localMap X S f a b) (cChart X a x)
      (localLift f D.lift a b (cChart X a x) w) = w := by
  have hd (t : S.model) : mat X S f x (liftMatrix f D.lift x t) = t :=
    D.right_inverse x t
  rw [D.localLift_at a b x ha, localMap_frame X S f f.holomorphic a b x ha hb,
    hd, frame_unframe S b (f x) hb]

private theorem horizontal_chart (a : X.carrier) (b : S.carrier) (x : X.carrier)
    (ha : x ∈ (cChart X a).source) (hb : f x ∈ (cChart S b).source)
    (v : HiggsMorphisms.Field S) :
    component X a (D.horizontal v) =ᶠ[𝓝 (cChart X a x)]
      fun z => localLift f D.lift a b z (component S b v (localMap X S f a b z)) := by
  apply eq_in_chart X a x ha
  filter_upwards [nearCharts X S f f.holomorphic a b x ha hb] with y hy
  rw [component_at X a (D.horizontal v) y hy.1,
    localMap_at X S f a b y hy.1, component_at S b v (f y) hy.2,
    D.localLift_frame a b y hy.1 hy.2, D.horizontal_value]

/-- A holomorphic splitting lifts every local holomorphic base field to
a holomorphic field on the inverse image of its domain. -/
theorem horizontal_holomorphic {U : Set S.carrier} {v : HiggsMorphisms.Field S}
    (hv : HolomorphicFieldOn S U v) :
    HolomorphicFieldOn X (f ⁻¹' U) (D.horizontal v) := by
  intro x hx a ha
  let b := f x
  have hb : f x ∈ (cChart S b).source := mem_chart_source S.model (f x)
  have dv : DifferentiableAt ℂ (component S b v)
      (localMap X S f a b (cChart X a x)) := by
    rw [localMap_at X S f a b x ha]
    exact hv (f x) hx b hb
  have dq := (localMap_hasFDeriv X S f f.holomorphic a b x ha hb).differentiableAt
  have hd := ((D.holomorphic a b x ha hb).hasFDerivAt.clm_apply
    (dv.comp (cChart X a x) dq).hasFDerivAt).differentiableAt
  exact hd.congr_of_eventuallyEq (D.horizontal_chart a b x ha hb v)

/-- The bracket difference with the sign of Definition 1.1. -/
def curvatureOn (u v : HiggsMorphisms.Field S) : HiggsMorphisms.Field X :=
  fun x => mlieBracket (cModel X) (D.horizontal u) (D.horizontal v) x -
    D.horizontal (mlieBracket (cModel S) u v) x

private theorem curvature_value (u v : HiggsMorphisms.Field S) (x : X.carrier) :
    asModel X x (D.curvatureOn u v x) =
      asModel X x (mlieBracket (cModel X) (D.horizontal u) (D.horizontal v) x) -
      asModel X x (D.horizontal (mlieBracket (cModel S) u v) x) := rfl

/-- Naturality of the bracket and the splitting identity place the
difference in the genuine vertical tangent space. -/
private theorem vertical_on {U : Set S.carrier} {u v : HiggsMorphisms.Field S}
    (hu : HolomorphicFieldOn S U u) (hv : HolomorphicFieldOn S U v)
    (x : X.carrier) (hx : f x ∈ U) :
    mat X S f x (asModel X x (D.curvatureOn u v x)) = 0 := by
  have ha : x ∈ (cChart X x).source := mem_chart_source X.model x
  have hb : f x ∈ (cChart S (f x)).source := mem_chart_source S.model (f x)
  have rel (w : HiggsMorphisms.Field S) (y : X.carrier) :
      mat X S f y (asModel X y (D.horizontal w y)) =
        asModel S (f y) (w (f y)) := D.right_inverse y (w (f y))
  have h := projectToChart X S f f.holomorphic x (f x) hb
    (D.horizontal u) (D.horizontal v) u v
    (D.horizontal_holomorphic hu x hx x ha) (D.horizontal_holomorphic hv x hx x ha)
    (hu (f x) hx (f x) hb) (hv (f x) hx (f x) hb) (rel u) (rel v)
  rw [← bracket_center S u v (f x)] at h
  have hp := frame_injective S (f x) (f x) hb h
  rw [D.curvature_value, map_sub, hp, rel, sub_self]

/-- The coordinate calculation works in every pair of tangent frames.
It proves independence of the extensions of the base tangent vectors. -/
private theorem curvature_at_chart {U : Set S.carrier} {u v : HiggsMorphisms.Field S}
    (hu : HolomorphicFieldOn S U u) (hv : HolomorphicFieldOn S U v)
    (x : X.carrier) (hx : f x ∈ U) (a : X.carrier) (b : S.carrier)
    (ha : x ∈ (cChart X a).source) (hb : f x ∈ (cChart S b).source) :
    frame X a x (asModel X x (D.curvatureOn u v x)) =
      skewLift (localLift f D.lift a b) (cChart X a x)
        (frame S b (f x) (asModel S (f x) (u (f x))))
        (frame S b (f x) (asModel S (f x) (v (f x)))) := by
  have du : DifferentiableAt ℂ (component S b u)
      (localMap X S f a b (cChart X a x)) := by
    rw [localMap_at X S f a b x ha]
    exact hu (f x) hx b hb
  have dv : DifferentiableAt ℂ (component S b v)
      (localMap X S f a b (cChart X a x)) := by
    rw [localMap_at X S f a b x ha]
    exact hv (f x) hx b hb
  have h := defectCalc
    (localMap_hasFDeriv X S f f.holomorphic a b x ha hb).differentiableAt
    (D.holomorphic a b x ha hb) (D.local_right_inverse a b x ha hb) du dv
  have hc := lie_congr (D.horizontal_chart a b x ha hb u)
    (D.horizontal_chart a b x ha hb v)
  have hs := bracket_in_frame S hu hv (f x) hx b hb
  have ht := bracket_in_frame X (D.horizontal_holomorphic hu)
    (D.horizontal_holomorphic hv) x hx a ha
  rw [← hc, localMap_at X S f a b x ha, ← hs,
    D.localLift_frame a b x ha hb,
    component_at S b u (f x) hb, component_at S b v (f x) hb] at h
  rw [D.curvature_value, map_sub, ht, D.horizontal_value]
  exact h

/-- Fiberwise curvature in centered frames, transported back to TX. -/
private def raw (x : X.carrier) (a b : S.model) : X.model :=
  unframe X x x (skewLift (localLift f D.lift x (f x)) (cChart X x x)
    (frame S (f x) (f x) a) (frame S (f x) (f x) b))

private theorem raw_eq {U : Set S.carrier} {u v : HiggsMorphisms.Field S}
    (hu : HolomorphicFieldOn S U u) (hv : HolomorphicFieldOn S U v)
    (x : X.carrier) (hx : f x ∈ U) :
    D.raw x (asModel S (f x) (u (f x))) (asModel S (f x) (v (f x))) =
      asModel X x (D.curvatureOn u v x) := by
  have ha : x ∈ (cChart X x).source := mem_chart_source X.model x
  have hb : f x ∈ (cChart S (f x)).source := mem_chart_source S.model (f x)
  unfold raw
  rw [← D.curvature_at_chart hu hv x hx x (f x) ha hb,
    unframe_frame X x x ha]

private theorem raw_vertical (x : X.carrier) (a b : TangentSpace (cModel S) (f x)) :
    mat X S f x (D.raw x (asModel S (f x) a) (asModel S (f x) b)) = 0 := by
  obtain ⟨u,hu,hua⟩ := localFieldThrough S (f x) a
  obtain ⟨v,hv,hvb⟩ := localFieldThrough S (f x) b
  have hx : f x ∈ (cChart S (f x)).source := mem_chart_source S.model (f x)
  have h : mat X S f x (D.raw x (asModel S (f x) (u (f x)))
      (asModel S (f x) (v (f x)))) = 0 := by
    rw [D.raw_eq hu hv x hx]
    exact D.vertical_on hu hv x hx
  rw [hua,hvb] at h
  exact h

private theorem raw_add_left (x : X.carrier) (a b c : S.model) :
    D.raw x (a + b) c = D.raw x a c + D.raw x b c := by
  simp only [raw, map_add, add_apply]

private theorem raw_add_right (x : X.carrier) (a b c : S.model) :
    D.raw x a (b + c) = D.raw x a b + D.raw x a c := by
  simp only [raw, map_add]

private theorem raw_smul_left (x : X.carrier) (r : ℂ) (a b : S.model) :
    D.raw x (r • a) b = r • D.raw x a b := by
  simp only [raw, map_smul, smul_apply]

private theorem raw_smul_right (x : X.carrier) (r : ℂ) (a b : S.model) :
    D.raw x a (r • b) = r • D.raw x a b := by
  simp only [raw, map_smul]

private theorem raw_diag (x : X.carrier) (a : S.model) : D.raw x a a = 0 := by
  rw [raw, skew_apply, sub_self, map_zero]

private def curvLine (x : X.carrier) (a : TangentSpace (cModel S) (f x)) :
    TangentSpace (cModel S) (f x) →ₗ[ℂ] Vertical f x where
  toFun b := ⟨D.raw x (asModel S (f x) a) (asModel S (f x) b),
    D.raw_vertical x a b⟩
  map_add' := by
    intro b c
    apply Subtype.ext
    exact D.raw_add_right x (asModel S (f x) a)
      (asModel S (f x) b) (asModel S (f x) c)
  map_smul' := by
    intro r b
    apply Subtype.ext
    exact D.raw_smul_right x r (asModel S (f x) a) (asModel S (f x) b)

private def curvBilin (x : X.carrier) :
    TangentSpace (cModel S) (f x) →ₗ[ℂ]
      TangentSpace (cModel S) (f x) →ₗ[ℂ] Vertical f x where
  toFun := D.curvLine x
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact D.raw_add_left x (asModel S (f x) a)
      (asModel S (f x) b) (asModel S (f x) c)
  map_smul' := by
    intro r a
    apply LinearMap.ext
    intro b
    apply Subtype.ext
    exact D.raw_smul_left x r (asModel S (f x) a) (asModel S (f x) b)

/-- The curvature morphism of a holomorphic connection. Its verticality,
alternation, complex bilinearity and holomorphicity all follow from the
splitting and the Lie bracket calculation. -/
def curvature : HolomorphicVerticalTwoForm f := by
  refine ⟨D.curvBilin, ?_, ?_⟩
  · intro x a
    apply Subtype.ext
    exact D.raw_diag x (asModel S (f x) a)
  · intro U hU u v hu hv
    have ho : IsOpen (f ⁻¹' U) := hU.preimage f.holomorphic.continuous
    have hh := bracket_hol X ho (D.horizontal_holomorphic hu) (D.horizontal_holomorphic hv)
    have hk := D.horizontal_holomorphic (bracket_hol S hU hu hv)
    apply hol_of_sub X ho hh hk
    intro x hx
    exact (D.raw_eq hu hv x hx).trans (D.curvature_value u v x)

/-- The local-field characterization of curvature in Definition 1.1. -/
def IsCurvature (F : HolomorphicVerticalTwoForm f) : Prop :=
  ∀ U : Set S.carrier, IsOpen U → ∀ u v : HiggsMorphisms.Field S,
    HolomorphicFieldOn S U u → HolomorphicFieldOn S U v →
    ∀ x : X.carrier, f x ∈ U →
      (F.val x (u (f x)) (v (f x))).val = D.curvatureOn u v x

theorem curvature_spec : D.IsCurvature D.curvature := by
  intro U _ u v hu hv x hx
  exact D.raw_eq hu hv x hx

/-- Evaluation of the constructed bundle morphism gives the stated
manifold Lie bracket difference on every local holomorphic pair. -/
theorem curvature_apply {U : Set S.carrier} (hU : IsOpen U)
    {u v : HiggsMorphisms.Field S} (hu : HolomorphicFieldOn S U u)
    (hv : HolomorphicFieldOn S U v) (x : X.carrier) (hx : f x ∈ U) :
    (D.curvature.val x (u (f x)) (v (f x))).val =
      mlieBracket (cModel X) (D.horizontal u) (D.horizontal v) x -
        D.horizontal (mlieBracket (cModel S) u v) x :=
  D.curvature_spec U hU u v hu hv x hx

theorem curvature_unique {F G : HolomorphicVerticalTwoForm f}
    (hF : D.IsCurvature F) (hG : D.IsCurvature G) : F = G := by
  apply Subtype.ext
  funext x
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  let U := (cChart S (f x)).source
  have hU : IsOpen U := (cChart S (f x)).open_source
  have hx : f x ∈ U := mem_chart_source S.model (f x)
  obtain ⟨u,hu,hua⟩ := localFieldThrough S (f x) a
  obtain ⟨v,hv,hvb⟩ := localFieldThrough S (f x) b
  have e : (F.val x (u (f x)) (v (f x))).val =
      (G.val x (u (f x)) (v (f x))).val :=
    (hF U hU u v hu hv x hx).trans (hG U hU u v hu hv x hx).symm
  rw [hua,hvb] at e
  exact Subtype.ext e

theorem curvature_existsUnique :
    ∃! F : HolomorphicVerticalTwoForm f, D.IsCurvature F := by
  exact ⟨D.curvature, D.curvature_spec,
    fun F hF => D.curvature_unique hF D.curvature_spec⟩

/-- Integrability or flatness means vanishing of the curvature morphism. -/
def IsFlat : Prop := D.curvature = zeroForm f

abbrev IsIntegrable : Prop := D.IsFlat

theorem isFlat_iff_form_zero {F : HolomorphicVerticalTwoForm f}
    (hF : D.IsCurvature F) : D.IsFlat ↔ F = zeroForm f := by
  change D.curvature = zeroForm f ↔ F = zeroForm f
  rw [D.curvature_unique hF D.curvature_spec]

/-- Equivalent bracket preservation on arbitrary open subsets of the base. -/
theorem isFlat_iff_bracket :
    D.IsFlat ↔ ∀ U : Set S.carrier, IsOpen U →
      ∀ u v : HiggsMorphisms.Field S,
        HolomorphicFieldOn S U u → HolomorphicFieldOn S U v →
        ∀ x : X.carrier, f x ∈ U →
          mlieBracket (cModel X) (D.horizontal u) (D.horizontal v) x =
            D.horizontal (mlieBracket (cModel S) u v) x := by
  constructor
  · intro h U hU u v hu hv x hx
    have e := D.curvature_spec U hU u v hu hv x hx
    change D.curvature = zeroForm f at h
    rw [h] at e
    have ez : D.curvatureOn u v x = 0 := e.symm
    unfold curvatureOn at ez
    exact sub_eq_zero.mp ez
  · intro h
    change D.curvature = zeroForm f
    refine D.curvature_unique D.curvature_spec ?_
    intro U hU u v hu hv x hx
    change (0 : TangentSpace (cModel X) x) = D.curvatureOn u v x
    unfold curvatureOn
    exact (sub_eq_zero.mpr (h U hU u v hu hv x hx)).symm

private theorem curvature_in_chart (a : X.carrier) (b : S.carrier) (x : X.carrier)
    (ha : x ∈ (cChart X a).source) (hb : f x ∈ (cChart S b).source)
    (t w : TangentSpace (cModel S) (f x)) :
    frame X a x (asModel X x (D.curvature.val x t w).val) =
      skewLift (localLift f D.lift a b) (cChart X a x)
        (frame S b (f x) (asModel S (f x) t))
        (frame S b (f x) (asModel S (f x) w)) := by
  obtain ⟨u,hu,hu'⟩ := localFieldThrough S (f x) t
  obtain ⟨v,hv,hv'⟩ := localFieldThrough S (f x) w
  have hx : f x ∈ (cChart S (f x)).source := mem_chart_source S.model (f x)
  have e := D.curvature_at_chart hu hv x hx a b ha hb
  have he := D.curvature_spec (cChart S (f x)).source
    (cChart S (f x)).open_source u v hu hv x hx
  rw [← he, hu', hv'] at e
  exact e

/-- Horizontal vector field associated to a fixed base direction in charts. -/
def chartHorizontal (a : X.carrier) (b : S.carrier) (u : S.model)
    (z : X.model) : X.model := localLift f D.lift a b z u

private theorem fixed_bracket (a : X.carrier) (b : S.carrier) (x : X.carrier)
    (ha : x ∈ (cChart X a).source) (hb : f x ∈ (cChart S b).source)
    (u v : S.model) :
    lieBracket ℂ (D.chartHorizontal a b u) (D.chartHorizontal a b v)
      (cChart X a x) = skewLift (localLift f D.lift a b) (cChart X a x) u v := by
  have h := defectCalc (u := fun _ : S.model => u) (v := fun _ : S.model => v)
    (localMap_hasFDeriv X S f f.holomorphic a b x ha hb).differentiableAt
    (D.holomorphic a b x ha hb) (D.local_right_inverse a b x ha hb)
    (by apply differentiableAt_const) (by apply differentiableAt_const)
  have hc (z : S.model) :
      lieBracket ℂ (fun _ : S.model => u) (fun _ : S.model => v) z = 0 := by
    simp [lieBracket_eq]
  rw [hc, map_zero, sub_zero] at h
  exact h

/-- Flatness can be checked using fixed base directions in tangent
frames, in every base dimension. -/
theorem isFlat_iff_fixed_directions :
    D.IsFlat ↔ ∀ (a : X.carrier) (b : S.carrier) (x : X.carrier),
      x ∈ (cChart X a).source → f x ∈ (cChart S b).source →
      ∀ u v : S.model,
        lieBracket ℂ (D.chartHorizontal a b u) (D.chartHorizontal a b v)
          (cChart X a x) = 0 := by
  constructor
  · intro h a b x ha hb u v
    change D.curvature = zeroForm f at h
    let t : TangentSpace (cModel S) (f x) := unframe S b (f x) u
    let w : TangentSpace (cModel S) (f x) := unframe S b (f x) v
    have ht : frame S b (f x) (asModel S (f x) t) = u :=
      frame_unframe S b (f x) hb u
    have hw : frame S b (f x) (asModel S (f x) w) = v :=
      frame_unframe S b (f x) hb v
    have hz : asModel X x (D.curvature.val x t w).val = 0 := by
      rw [h]
      rfl
    have e := D.curvature_in_chart a b x ha hb t w
    rw [hz, map_zero, ht, hw] at e
    exact (D.fixed_bracket a b x ha hb u v).trans e.symm
  · intro h
    change D.curvature = zeroForm f
    apply Subtype.ext
    funext x
    apply LinearMap.ext
    intro t
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    have ha : x ∈ (cChart X x).source := mem_chart_source X.model x
    have hb : f x ∈ (cChart S (f x)).source := mem_chart_source S.model (f x)
    have e := D.curvature_in_chart x (f x) x ha hb t w
    have hz (u v : S.model) :
        skewLift (localLift f D.lift x (f x)) (cChart X x x) u v = 0 :=
      (D.fixed_bracket x (f x) x ha hb u v).symm.trans (h x (f x) x ha hb u v)
    rw [hz] at e
    have h0 : asModel X x (D.curvature.val x t w).val = 0 :=
      frame_injective X x x ha (e.trans (frame X x x).map_zero.symm)
    exact h0

/-- The corresponding coordinate derivative criterion, with the order of
the two derivatives used for horizontal fields in adapted charts. -/
theorem isFlat_iff_chart_derivatives :
    D.IsFlat ↔ ∀ (a : X.carrier) (b : S.carrier) (x : X.carrier),
      x ∈ (cChart X a).source → f x ∈ (cChart S b).source →
      ∀ u v : S.model,
        fderiv ℂ (D.chartHorizontal a b v) (cChart X a x)
            (D.chartHorizontal a b u (cChart X a x)) =
          fderiv ℂ (D.chartHorizontal a b u) (cChart X a x)
            (D.chartHorizontal a b v (cChart X a x)) := by
  rw [D.isFlat_iff_fixed_directions]
  simp only [lieBracket_eq, sub_eq_zero]

end HolomorphicConnection
end NzLean.ComplexGeometry.Definition11

end
