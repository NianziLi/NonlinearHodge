import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuExteriorSum

/-! Differentiating metric traces without differentiating an orthonormal frame. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Siu

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] {G : E → Bil E} {x : E} {e : ι → E}

def realTrace : (E →L[ℝ] E) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A : E →L[ℝ] E => LinearMap.trace ℝ E A.toLinearMap
      map_add' := fun A B => (LinearMap.trace ℝ E).map_add A.toLinearMap B.toLinearMap
      map_smul' := fun t A => (LinearMap.trace ℝ E).map_smul t A.toLinearMap }

lemma realTrace_frame (he : SpatialFrame G x e) (A : E →L[ℝ] E) :
    realTrace A = ∑ i, G x (A (e i)) (e i) := by
  let B := A.toLinearMap
  have h : B = ∑ i, ((G x).flip (e i)).toLinearMap.smulRight (B (e i)) := by
    ext v
    have h₁ := congrArg B (he.expand v)
    simp only [map_sum,map_smul] at h₁
    rw [LinearMap.sum_apply]
    exact h₁.symm
  change LinearMap.trace ℝ E B = _
  conv_lhs => rw [h,map_sum]
  exact Finset.sum_congr rfl fun i _ => LinearMap.trace_smulRight _ _

def metricTrace (g B : Bil E) := realTrace (g.inverse.comp B)

lemma metricTrace_frame (hi : (G x).IsInvertible) (he : SpatialFrame G x e) (B : Bil E) :
    metricTrace (G x) B = ∑ i, B (e i) (e i) := by
  rw [metricTrace,realTrace_frame he]
  apply Finset.sum_congr rfl
  intro i _
  have h (a : E →L[ℝ] ℝ) : G x ((G x).inverse a) = a := by
    generalize G x = g at hi ⊢
    obtain ⟨p,rfl⟩ := hi
    rw [ContinuousLinearMap.inverse_equiv]
    exact p.apply_symm_apply a
  rw [ContinuousLinearMap.comp_apply,h]

lemma metricTrace_smooth (hi : (G x).IsInvertible) (hg : ContDiffAt ℝ ∞ G x)
    {B : E → Bil E} (hB : ContDiffAt ℝ ∞ B x) :
    ContDiffAt ℝ ∞ (fun y => metricTrace (G y) (B y)) x := by
  have h : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (G x) := hi.contDiffAt_map_inverse
  exact realTrace.contDiff.contDiffAt.comp x ((h.comp x hg).clm_comp hB)

/-- Differentiate the contraction in a fixed orthonormal frame at the
base point. The two correction terms differentiate the metric inverse. -/
theorem metricTrace_derivative (hg : ContDiffAt ℝ ∞ G x)
    (hi : ∀ᶠ y in 𝓝 x, (G y).IsInvertible)
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hc : MetricCompatibleAt G Γ x)
    (he : SpatialFrame G x e) {B : E → Bil E} (hB : ContDiffAt ℝ ∞ B x) (u : E) :
    fderiv ℝ (fun y => metricTrace (G y) (B y)) x u =
      ∑ i, (fderiv ℝ B x u (e i) (e i) - B x (Γ x u (e i)) (e i) -
        B x (e i) (Γ x u (e i))) := by
  let A := fun y => (G y).inverse.comp (B y)
  have hA : DifferentiableAt ℝ A x := by
    have h : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (G x) :=
      hi.self_of_nhds.contDiffAt_map_inverse
    exact ((h.comp x hg).clm_comp hB).differentiableAt (by simp)
  have hid : (fun y => (G y).comp (A y)) =ᶠ[𝓝 x] B := by
    filter_upwards [hi] with y hy
    have h (a : E →L[ℝ] ℝ) : G y ((G y).inverse a) = a := by
      generalize G y = g at hy ⊢
      obtain ⟨p,rfl⟩ := hy
      rw [ContinuousLinearMap.inverse_equiv]
      exact p.apply_symm_apply a
    exact ContinuousLinearMap.ext fun v => h _
  have heq (v w : E) : G x (A x v) w = B x v w :=
    DFunLike.congr_fun (DFunLike.congr_fun hid.eq_of_nhds v) w
  have hd := ((hg.differentiableAt (by simp)).hasFDerivAt.clm_comp hA.hasFDerivAt)
  have hd' (v w : E) : fderiv ℝ B x u v w =
      G x (fderiv ℝ A x u v) w + fderiv ℝ G x u (A x v) w := by
    rw [← hid.fderiv_eq,hd.fderiv]
    rfl
  let P := Γ x u
  let Z := fderiv ℝ A x u + P.comp (A x) - (A x).comp P
  have htr : realTrace (P.comp (A x)) = realTrace ((A x).comp P) :=
    LinearMap.trace_mul_comm ℝ P.toLinearMap (A x).toLinearMap
  have hD : fderiv ℝ (fun y => metricTrace (G y) (B y)) x u = realTrace Z := by
    change fderiv ℝ (realTrace ∘ A) x u = _
    rw [(realTrace.hasFDerivAt.comp x hA.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply,Z,map_sub,map_add,htr,add_sub_cancel_right]
  rw [hD,realTrace_frame he]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Z,sub_apply,add_apply,
    ContinuousLinearMap.comp_apply,map_sub,map_add,hd',hc u (A x (e i)) (e i),heq,P]
  ring


local instance bilAGN : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance bilNS : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

def traceSlice (J : E →L[ℝ] E) (C : Three E) (v : E) : Bil E :=
  ((C (J v)).flip.comp J).flip

def traceForm (J : E →L[ℝ] E) (g : Bil E) (C : Three E) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => metricTrace g (traceSlice J C v)
      map_add' := by
        intro v w
        have h : traceSlice J C (v+w) = traceSlice J C v + traceSlice J C w := by
          ext u z
          change C (J (v+w)) u (J z) = C (J v) u (J z) + C (J w) u (J z)
          rw [map_add,map_add,add_apply,add_apply]
        rw [h]
        unfold metricTrace
        rw [ContinuousLinearMap.comp_add,map_add]
      map_smul' := by
        intro r v
        have h : traceSlice J C (r • v) = r • traceSlice J C v := by
          ext u z
          change C (J (r • v)) u (J z) = r • C (J v) u (J z)
          rw [map_smul,map_smul,smul_apply,smul_apply]
        rw [h]
        unfold metricTrace
        rw [ContinuousLinearMap.comp_smul,map_smul]
        rfl }

lemma traceForm_eval (J : E →L[ℝ] E) (C : Three E) (hi : (G x).IsInvertible)
    (he : SpatialFrame G x e) (v : E) :
    traceForm J (G x) C v = ∑ i, C (J v) (e i) (J (e i)) :=
  metricTrace_frame hi he (traceSlice J C v)

variable {J : E →L[ℝ] E} {c : E → Three E}

private lemma slice_smooth (h : ContDiffAt ℝ ∞ c x) (J : E →L[ℝ] E) (v : E) :
    ContDiffAt ℝ ∞ (fun y => traceSlice J (c y) v) x := by
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  intro u
  rw [contDiffWithinAt_clm_apply]
  intro w
  rw [contDiffWithinAt_univ]
  exact (((h.clm_apply contDiffAt_const).clm_apply contDiffAt_const).clm_apply contDiffAt_const)

lemma traceForm_smooth (J : E →L[ℝ] E) (h : ContDiffAt ℝ ∞ c x)
    (hi : (G x).IsInvertible) (hg : ContDiffAt ℝ ∞ G x) :
    ContDiffAt ℝ ∞ (fun y => traceForm J (G y) (c y)) x := by
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  intro v
  rw [contDiffWithinAt_univ]
  exact metricTrace_smooth hi hg (slice_smooth h J v)

lemma traceForm_deriv (J : E →L[ℝ] E) (h : ContDiffAt ℝ ∞ c x)
    (hg : ContDiffAt ℝ ∞ G x) (hi : ∀ᶠ y in 𝓝 x, (G y).IsInvertible)
    {Γ : E → E →L[ℝ] E →L[ℝ] E} (hc : MetricCompatibleAt G Γ x)
    (he : SpatialFrame G x e) (v : E) :
    let a := fun y => traceForm J (G y) (c y)
    fderiv ℝ a x v v - a x (Γ x v v) = ∑ i, traceEntry J c (Γ x) x v (e i) := by
  intro a
  let B := fun y => traceSlice J (c y) v
  have ha : DifferentiableAt ℝ a x :=
    (traceForm_smooth J h hi.self_of_nhds hg).differentiableAt (by simp)
  have hb : ContDiffAt ℝ ∞ B x := slice_smooth h J v
  have hd : fderiv ℝ a x v v = fderiv ℝ (fun y => metricTrace (G y) (B y)) x v := by
    let ev := ContinuousLinearMap.apply ℝ ℝ v
    exact (DFunLike.congr_fun (ev.hasFDerivAt.comp x ha.hasFDerivAt).fderiv v).symm
  have hB (w : E) : fderiv ℝ B x v w w =
      fderiv ℝ (fun y => c y (J v) w (J w)) x v := by
    let ev : Bil E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ w).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) w)
    have hd := (hb.differentiableAt (by simp)).hasFDerivAt
    exact (DFunLike.congr_fun (ev.hasFDerivAt.comp x hd).fderiv v).symm
  rw [hd,metricTrace_derivative hg hi hc he hb,
    show a x _ = _ from traceForm_eval J (c x) hi.self_of_nhds he (Γ x v v),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hB]
  rfl

omit [FiniteDimensional ℝ E] in
lemma complex_frame (he : SpatialFrame G x e)
    (hJ : ∀ u, J (J u) = -u) (hiso : ∀ v w, G x (J v) (J w) = G x v w) :
    SpatialFrame G x (fun i => J (e i)) := by
  refine ⟨fun i => (hiso _ _).trans (he.unit i),
    fun i j h => (hiso _ _).trans (he.orth i j h),?_⟩
  intro v
  have h (w : E) : G x v (J w) = G x (-(J v)) w := by
    rw [← hiso (-(J v)) w, map_neg,hJ, neg_neg]
  have hw := congrArg J (he.expand (-(J v)))
  simp only [map_sum,map_smul,map_neg,hJ,neg_neg] at hw
  simp_rw [h]
  simpa only [map_neg] using hw

lemma same_trace (he : SpatialFrame G x e) (hi : (G x).IsInvertible)
    (hJ : ∀ u, J (J u) = -u) (hiso : ∀ v w, G x (J v) (J w) = G x v w)
    (a : E → E →L[ℝ] ℝ) (Γ : E →L[ℝ] E →L[ℝ] E) :
    ∑ i, (fderiv ℝ a x (J (e i)) (J (e i)) - a x (Γ (J (e i)) (J (e i)))) =
      ∑ i, (fderiv ℝ a x (e i) (e i) - a x (Γ (e i) (e i))) := by
  let B : Bil E := fderiv ℝ a x -
    ((ContinuousLinearMap.compL ℝ E E ℝ) (a x)).comp Γ
  exact (metricTrace_frame hi (complex_frame he hJ hiso) B).symm.trans (metricTrace_frame hi he B)

omit [FiniteDimensional ℝ E] in
lemma frame_transported {V : E →L[ℝ] E} (hV : Function.Surjective V)
    {b : Bil E} (h : ∀ v w, b (V v) (V w) = G x v w)
    (he : SpatialFrame G x e) :
    SpatialFrame (fun _ : E => b) x (fun i => V (e i)) := by
  refine ⟨fun i => (h _ _).trans (he.unit i),
    fun i j hij => (h _ _).trans (he.orth i j hij),?_⟩
  intro v
  obtain ⟨w,rfl⟩ := hV v
  have hw := congrArg V (he.expand w)
  simp only [map_sum,map_smul] at hw
  simp only [h,hw]

lemma traceForm_change {V : E →L[ℝ] E} (hV : Function.Surjective V)
    (hj : ∀ v, V (J v) = J (V v))
    {b : Bil E} (hb : b.IsInvertible) (h : ∀ v w, b (V v) (V w) = G x v w)
    (hi : (G x).IsInvertible) (he : SpatialFrame G x e)
    {C D : Three E} (hC : ∀ u v w, C u v w = D (V u) (V v) (V w)) :
    traceForm J (G x) C = (traceForm J b D).comp V := by
  have hfr := frame_transported hV h he
  apply ContinuousLinearMap.ext
  intro v
  exact (traceForm_eval J C hi he v).trans ((Finset.sum_congr rfl
    (fun i _ => by rw [hC,hj,hj])).trans (traceForm_eval J D hb hfr (V v)).symm)
end ComplexFiberBundle.Geometry.HarmonicMetrics.Siu
end
