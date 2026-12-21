import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Tactic.Abel
import NonlinearBKNMorphism.Geometry.ComplexBundles.UnderlyingRealManifold

/- Li–Sheng, arXiv:2602.13838v3, §5, proof of Lemma 5.12 near
line 1945. This is the auxiliary homotopy formula used in the
preservation of the real cohomology class.

Tangent vectors are represented in the preferred chart at each point.
The chart expressions transport them by the derivatives of coordinate
changes. The parameter is the first coordinate. A map defined on the
open cylinder can be extended by (t,y) ↦ y outside it. All derivatives
and integrals below use only its restriction to the open cylinder. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

abbrev Bil (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

variable {E V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Pullback of a bilinear form by a linear map. -/
def reparam (A : Bil E) (L : V →L[ℝ] E) : Bil V :=
  ((ContinuousLinearMap.compL ℝ V E ℝ).flip L).comp (A.comp L)

private lemma reparam_comp (A : Bil E) (L : V →L[ℝ] E) (K : W →L[ℝ] V) :
    reparam (reparam A L) K = reparam A (L.comp K) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rfl

/-- Vanishing of the exterior derivative evaluated on fixed coordinate vectors. -/
def closedAt (A : E → Bil E) (x : E) : Prop :=
  ∀ u v w : E, fderiv ℝ A x u v w =
    fderiv ℝ A x v u w - fderiv ℝ A x w u v

private def evalTwo (u v : E) : Bil E →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u)

private def modelPull (A : E → Bil E) (g : V → E) (p : V) : Bil V :=
  reparam (A (g p)) (fderiv ℝ g p)

private lemma smoothModelPull {A : E → Bil E} {g : V → E} {p : V}
    (hA : ContDiffAt ℝ ∞ A (g p)) (hg : ContDiffAt ℝ ∞ g p) :
    ContDiffAt ℝ ∞ (modelPull A g) p := by
  have hL : ContDiffAt ℝ ∞ (fderiv ℝ g) p := hg.fderiv_right (by simp)
  have hC : ContDiffAt ℝ ∞
      (fun z => (ContinuousLinearMap.compL ℝ V E ℝ).flip (fderiv ℝ g z)) p :=
    (ContinuousLinearMap.compL ℝ V E ℝ).flip.contDiff.contDiffAt.comp p hL
  exact hC.clm_comp ((hA.comp p hg).clm_comp hL)

private lemma diffApply {a : V → E →L[ℝ] W} {b : V → E} {p : V}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (u : V) :
    fderiv ℝ (fun z => a z (b z)) p u =
      fderiv ℝ a p u (b p) + a p (fderiv ℝ b p u) := by
  rw [(ha.hasFDerivAt.clm_apply hb.hasFDerivAt).fderiv]
  simp [add_comm]

private lemma diffEval {a : V → E →L[ℝ] W} {p : V}
    (ha : DifferentiableAt ℝ a p) (u : V) (v : E) :
    fderiv ℝ (fun z => a z v) p u = fderiv ℝ a p u v := by
  exact congrArg (fun L : V →L[ℝ] W => L u)
    ((ContinuousLinearMap.apply ℝ W v).hasFDerivAt.comp p ha.hasFDerivAt).fderiv

private lemma modelPullDeriv {A : E → Bil E} {g : V → E} {p : V}
    (hA : ContDiffAt ℝ ∞ A (g p)) (hg : ContDiffAt ℝ ∞ g p) (u v w : V) :
    fderiv ℝ (modelPull A g) p u v w =
      fderiv ℝ A (g p) (fderiv ℝ g p u) (fderiv ℝ g p v) (fderiv ℝ g p w) +
      A (g p) (fderiv ℝ (fderiv ℝ g) p u v) (fderiv ℝ g p w) +
      A (g p) (fderiv ℝ g p v) (fderiv ℝ (fderiv ℝ g) p u w) := by
  have hL : ContDiffAt ℝ ∞ (fderiv ℝ g) p := hg.fderiv_right (by simp)
  have dg := hg.differentiableAt (by simp)
  have da := hA.differentiableAt (by simp)
  have dl := hL.differentiableAt (by simp)
  have db := (smoothModelPull hA hg).differentiableAt (by simp)
  have dv (r : V) : DifferentiableAt ℝ (fun z => fderiv ℝ g z r) p :=
    ((ContinuousLinearMap.apply ℝ E r).hasFDerivAt.comp p dl.hasFDerivAt).differentiableAt
  have dc : DifferentiableAt ℝ (fun z => A (g z)) p := da.comp p dg
  have d1 : DifferentiableAt ℝ (fun z => A (g z) (fderiv ℝ g z v)) p :=
    (dc.hasFDerivAt.clm_apply (dv v).hasFDerivAt).differentiableAt
  have e1 : fderiv ℝ (fun z => A (g z)) p =
      (fderiv ℝ A (g p)).comp (fderiv ℝ g p) :=
    (da.hasFDerivAt.comp p dg.hasFDerivAt).fderiv
  have e2 : fderiv ℝ (modelPull A g) p u v w =
      fderiv ℝ (fun z => A (g z) (fderiv ℝ g z v) (fderiv ℝ g z w)) p u :=
    (congrArg (fun L : V →L[ℝ] ℝ => L u)
      ((evalTwo v w).hasFDerivAt.comp p db.hasFDerivAt).fderiv).symm
  rw [e2, diffApply d1 (dv w) u, diffApply dc (dv v) u,
    diffEval dl u v, diffEval dl u w, e1]
  rfl

/-- The second derivative terms in the exterior derivative of a pullback
cancel by symmetry of the Hessian and skew symmetry of the form. -/
private lemma closedModelPull {A : E → Bil E} {g : V → E} {p : V}
    (hA : ContDiffAt ℝ ∞ A (g p)) (hg : ContDiffAt ℝ ∞ g p)
    (ha : ∀ v w, A (g p) v w = -(A (g p) w v))
    (hc : closedAt A (g p)) : closedAt (modelPull A g) p := by
  have hs : ∀ r s : V, fderiv ℝ (fderiv ℝ g) p r s =
      fderiv ℝ (fderiv ℝ g) p s r :=
    hg.isSymmSndFDerivAt (by simp)
  intro u v w
  rw [modelPullDeriv hA hg u v w, modelPullDeriv hA hg v u w,
    modelPullDeriv hA hg w u v, hs v u, hs w u, hs w v,
    ha (fderiv ℝ (fderiv ℝ g) p u w) (fderiv ℝ g p v),
    hc (fderiv ℝ g p u) (fderiv ℝ g p v) (fderiv ℝ g p w)]
  abel

private lemma spaceLine (t : ℝ) (x : E) :
    HasFDerivAt (fun z : E => (t,z)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
  (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)

private lemma timeLine (t : ℝ) (x : E) :
    HasFDerivAt (fun s : ℝ => (s,x)) (ContinuousLinearMap.inl ℝ ℝ E) t :=
  (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)

private lemma timeContinuous (A : ℝ × E → W) (x : E)
    (h : ∀ t ∈ uIcc (0 : ℝ) 1, ContinuousAt A (t,x)) :
    ContinuousOn (fun t : ℝ => A (t,x)) (uIcc (0 : ℝ) 1) := by
  intro t ht
  have hc : ContinuousAt (A ∘ (fun s : ℝ => (s,x))) t := by
    apply ContinuousAt.comp
    · exact h t ht
    · exact (timeLine t x).continuousAt
  exact hc.continuousWithinAt

private lemma mapIntegral [CompleteSpace V] [CompleteSpace W]
    (L : V →L[ℝ] W) {f : ℝ → V} (hf : IntervalIntegrable f volume 0 1) :
    L (∫ t in (0 : ℝ)..1, f t) = ∫ t in (0 : ℝ)..1, L (f t) := by
  have hi : Integrable f (volume.restrict (Ioc (0 : ℝ) 1)) := hf.1
  simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact (L.integral_comp_comm hi).symm

private def average (A : ℝ × E → W) (x : E) : W :=
  ∫ t in (0 : ℝ)..1, A (t,x)

private def spaceD (A : ℝ × E → W) (p : ℝ × E) : E →L[ℝ] W :=
  (fderiv ℝ A p).comp (ContinuousLinearMap.inr ℝ ℝ E)

private lemma continuousSpaceD {A : ℝ × E → W} {p : ℝ × E}
    (h : ContDiffAt ℝ ∞ A p) : ContinuousAt (spaceD A) p := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ A) p := h.fderiv_right (by simp)
  exact ((ContinuousLinearMap.compL ℝ E (ℝ × E) W).flip
    (ContinuousLinearMap.inr ℝ ℝ E)).continuous.continuousAt.comp hd.continuousAt

/-- Smoothness to every order follows from the parametric integral theorem
on the compact time interval. -/
private lemma smoothAverage [CompleteSpace W] {U : Set E} (ho : IsOpen U)
    (A : ℝ × E → W)
    (h : ∀ t ∈ uIcc (0 : ℝ) 1, ∀ x ∈ U, ContDiffAt ℝ ∞ A (t,x)) :
    ContDiffOn ℝ ∞ (average A) U := by
  unfold average
  apply ContDiffOn.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1)
    (n := ⊤) (f := fun x t => A (t,x)) ho
  intro p hp
  have hs : ContDiffAt ℝ ∞ (fun q : E × ℝ => (q.2,q.1)) p :=
    ((ContinuousLinearMap.snd ℝ E ℝ).prod
      (ContinuousLinearMap.fst ℝ E ℝ)).contDiff.contDiffAt
  exact ((h p.2 hp.2 p.1 hp.1).comp p hs).contDiffWithinAt

/-- A compact spatial ball supplies a uniform integrable bound for the
first spatial derivative. This also identifies the derivative of the integral. -/
private lemma derivativeAverage [FiniteDimensional ℝ E] [CompleteSpace W]
    {U : Set E} (ho : IsOpen U) (A : ℝ × E → W)
    (h : ∀ t ∈ uIcc (0 : ℝ) 1, ∀ y ∈ U, ContDiffAt ℝ ∞ A (t,y))
    (x : E) (hx : x ∈ U) :
    ContinuousOn (fun t => spaceD A (t,x)) (uIcc (0 : ℝ) 1) ∧
    HasFDerivAt (average A) (∫ t in (0 : ℝ)..1, spaceD A (t,x)) x := by
  letI := FiniteDimensional.proper ℝ E
  have hd : ContinuousOn (fun t => spaceD A (t,x)) (uIcc (0 : ℝ) 1) :=
    timeContinuous (spaceD A) x (fun t ht => continuousSpaceD (h t ht x hx))
  refine ⟨hd, ?_⟩
  have hi (y : E) (hy : y ∈ U) :
      IntervalIntegrable (fun t => A (t,y)) volume 0 1 :=
    (timeContinuous A y (fun t ht => (h t ht y hy).continuousAt)).intervalIntegrable
  have hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun t => A (t,y))
      (volume.restrict (uIoc (0 : ℝ) 1)) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    rw [uIoc_of_le zero_le_one]
    exact (hi y hy).1.aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun t => spaceD A (t,x))
      (volume.restrict (uIoc (0 : ℝ) 1)) := by
    rw [uIoc_of_le zero_le_one]
    have i : IntervalIntegrable (fun t => spaceD A (t,x)) volume 0 1 :=
      hd.intervalIntegrable
    exact i.1.aestronglyMeasurable
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have hk : IsCompact (uIcc (0 : ℝ) 1 ×ˢ Metric.closedBall x r) := by
    rw [uIcc_of_le zero_le_one]
    exact isCompact_Icc.prod (isCompact_closedBall x r)
  have hc : ContinuousOn (spaceD A) (uIcc (0 : ℝ) 1 ×ˢ Metric.closedBall x r) := by
    intro p hp
    exact (continuousSpaceD (h p.1 hp.1 p.2 (hrU hp.2))).continuousWithinAt
  obtain ⟨M, hM⟩ := hk.bddAbove_image hc.norm
  have sub : uIoc (0 : ℝ) 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one, uIcc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  have hb : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0 : ℝ) 1 →
      ∀ y ∈ Metric.closedBall x r, ‖spaceD A (t,y)‖ ≤ M := by
    refine Filter.Eventually.of_forall ?_
    intro t ht y hy
    exact hM (mem_image_of_mem _ (mk_mem_prod (sub ht) hy))
  have hdiff : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0 : ℝ) 1 →
      ∀ y ∈ Metric.closedBall x r,
        HasFDerivAt (fun z => A (t,z)) (spaceD A (t,y)) y := by
    refine Filter.Eventually.of_forall ?_
    intro t ht y hy
    exact ((h t (sub ht) y (hrU hy)).differentiableAt (by simp)).hasFDerivAt.comp y
      (spaceLine t y)
  have hMi : IntervalIntegrable (fun _ : ℝ => M) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have hderiv := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (μ := volume) (a := 0) (b := 1)
    (F := fun y t => A (t,y)) (F' := fun y t => spaceD A (t,y))
    (bound := fun _ => M) (Metric.closedBall_mem_nhds x hr)
    hm (hi x hx) hm' hb hMi hdiff
  exact hderiv

/-- Contraction with the time vector followed by restriction to a slice. -/
def insertTime (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Bil (ℝ × E) →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip
    (ContinuousLinearMap.inr ℝ ℝ E)).comp
      (ContinuousLinearMap.apply ℝ ((ℝ × E) →L[ℝ] ℝ) ((1 : ℝ),(0 : E)))

/-- Evaluating closedness on the time vector and two spatial vectors
gives the coordinate identity ∂ₜδₜ = d_Y αₜ. -/
private lemma sliceTimeDeriv {Ω : ℝ × E → Bil (ℝ × E)} {t : ℝ} {x : E}
    (hs : ContDiffAt ℝ ∞ Ω (t,x)) (hc : closedAt Ω (t,x)) (u v : E) :
    HasDerivAt (fun s => Ω (s,x) (0,u) (0,v))
      ((evalTwo u v - evalTwo v u) (spaceD (insertTime E ∘ Ω) (t,x))) t := by
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt
  have e : (evalTwo u v - evalTwo v u) (spaceD (insertTime E ∘ Ω) (t,x)) =
      fderiv ℝ Ω (t,x) (1,0) (0,u) (0,v) := by
    unfold spaceD
    rw [((insertTime E).hasFDerivAt.comp (t,x) hd).fderiv]
    exact (hc (1,0) (0,u) (0,v)).symm
  rw [e]
  exact ((evalTwo ((0 : ℝ),u) (0,v)).hasFDerivAt.comp t
    (hd.comp t (timeLine t x))).hasDerivAt

/-- Integrate the coordinate identity by the fundamental theorem of calculus. -/
private lemma integrateCylinder [FiniteDimensional ℝ E] {U : Set E} (ho : IsOpen U)
    (Ω : ℝ × E → Bil (ℝ × E))
    (h : ∀ t ∈ uIcc (0 : ℝ) 1, ∀ x ∈ U,
      ContDiffAt ℝ ∞ Ω (t,x) ∧ closedAt Ω (t,x)) :
    ContDiffOn ℝ ∞ (average (insertTime E ∘ Ω)) U ∧
    ∀ x ∈ U, ∀ u v : E,
      fderiv ℝ (average (insertTime E ∘ Ω)) x u v -
      fderiv ℝ (average (insertTime E ∘ Ω)) x v u =
      Ω (1,x) (0,u) (0,v) - Ω (0,x) (0,u) (0,v) := by
  have ha : ∀ t ∈ uIcc (0 : ℝ) 1, ∀ x ∈ U,
      ContDiffAt ℝ ∞ (insertTime E ∘ Ω) (t,x) :=
    fun t ht x hx => (insertTime E).contDiff.contDiffAt.comp (t,x) (h t ht x hx).1
  refine ⟨smoothAverage ho _ ha, ?_⟩
  intro x hx u v
  obtain ⟨hc, hd⟩ := derivativeAverage ho _ ha x hx
  let L := evalTwo u v - evalTwo v u
  have hi : IntervalIntegrable (fun t => spaceD (insertTime E ∘ Ω) (t,x)) volume 0 1 :=
    hc.intervalIntegrable
  rw [hd.fderiv]
  change L (∫ t in (0 : ℝ)..1, spaceD (insertTime E ∘ Ω) (t,x)) = _
  rw [mapIntegral L hi]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => Ω (s,x) (0,u) (0,v))
  · intro t ht
    exact sliceTimeDeriv (h t ht x hx).1 (h t ht x hx).2 u v
  · exact (L.continuous.comp_continuousOn hc).intervalIntegrable

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]

/-- Change from the chart at a to the chart at b. -/
def transition (a b : Y) (z : E) : E :=
  chartAt E b ((chartAt E a).symm z)

/-- Coordinates of a tangent vector in the preferred chart at its base point. -/
def chartD (a : Y) (z : E) : E →L[ℝ] E :=
  fderiv ℝ (transition a ((chartAt E a).symm z)) z

/-- The expression of a covector field in a fixed chart. -/
def oneChart (β : Y → E →L[ℝ] ℝ) (a : Y) (z : E) : E →L[ℝ] ℝ :=
  (β ((chartAt E a).symm z)).comp (chartD a z)

/-- The expression of a two-tensor in a fixed chart. -/
def twoChart (θ : Y → Bil E) (a : Y) (z : E) : Bil E :=
  reparam (θ ((chartAt E a).symm z)) (chartD a z)

/-- Smoothness and closedness of a real alternating two-form, expressed
in the covering family of manifold charts. -/
def SmoothClosed (θ : Y → Bil E) : Prop :=
  (∀ y : Y, ∀ u v : E, θ y u v = -(θ y v u)) ∧
  ∀ a : Y, ∀ z ∈ (chartAt E a).target,
    ContDiffAt ℝ ∞ (twoChart θ a) z ∧ closedAt (twoChart θ a) z

/-- Chartwise smoothness of the global covector field. -/
def SmoothOne (β : Y → E →L[ℝ] ℝ) : Prop :=
  ∀ a : Y, ∀ z ∈ (chartAt E a).target, ContDiffAt ℝ ∞ (oneChart β a) z

/-- Exterior derivative of a one-form in preferred coordinates. -/
def exteriorOne (β : Y → E →L[ℝ] ℝ) (y : Y) : Bil E :=
  let D := fderiv ℝ (oneChart β y) (chartAt E y y)
  D - D.flip

/-- Pullback computed by the differential between preferred coordinates. -/
def pullTwo (θ : Y → Bil E) (f : Y → Y) (y : Y) : Bil E :=
  reparam (θ (f y)) (fderiv ℝ
    (fun z : E => chartAt E (f y) (f ((chartAt E y).symm z))) (chartAt E y y))

def readHom (F : ℝ × Y → Y) (a : Y) (p : ℝ × E) : Y :=
  F (p.1, (chartAt E a).symm p.2)

def homCoordinates (F : ℝ × Y → Y) (a b : Y) (p : ℝ × E) : E :=
  chartAt E b (readHom F a p)

def homD (F : ℝ × Y → Y) (t : ℝ) (y : Y) : (ℝ × E) →L[ℝ] E :=
  fderiv ℝ (homCoordinates F y (F (t,y))) (t, chartAt E y y)

/-- The value of the pullback two-form on the cylinder. -/
def pullCylinder (θ : Y → Bil E) (F : ℝ × Y → Y) (t : ℝ) (y : Y) : Bil (ℝ × E) :=
  reparam (θ (F (t,y))) (homD F t y)

def keepTime (L : E →L[ℝ] E) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  (ContinuousLinearMap.fst ℝ ℝ E).prod (L.comp (ContinuousLinearMap.snd ℝ ℝ E))

def cylinderChart (θ : Y → Bil E) (F : ℝ × Y → Y) (a : Y) (p : ℝ × E) :
    Bil (ℝ × E) :=
  reparam (pullCylinder θ F p.1 ((chartAt E a).symm p.2)) (keepTime (chartD a p.2))

/-- The intrinsic integral, taken in the covector space at each point. -/
def primitive (θ : Y → Bil E) (F : ℝ × Y → Y) (y : Y) : E →L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, insertTime E (pullCylinder θ F t y)

private lemma centerChartD (a : Y) :
    chartD a (chartAt E a a) = ContinuousLinearMap.id ℝ E := by
  have hm := (chartAt E a).map_source (mem_chart_source E a)
  have he : transition a a =ᶠ[𝓝 (chartAt E a a)] (id : E → E) := by
    filter_upwards [(chartAt E a).open_target.mem_nhds hm] with z hz
    exact (chartAt E a).right_inv hz
  unfold chartD
  rw [(chartAt E a).left_inv (mem_chart_source E a)]
  have hd : fderiv ℝ (transition a a) (chartAt E a a) =
      fderiv ℝ id (chartAt E a a) := he.fderiv_eq
  exact hd.trans (hasFDerivAt_id _).fderiv

private lemma cylinderAtCenter (θ : Y → Bil E) (F : ℝ × Y → Y) (t : ℝ) (y : Y) :
    cylinderChart θ F y (t,chartAt E y y) = pullCylinder θ F t y := by
  have hid (A : Bil (ℝ × E)) :
      reparam A (keepTime (ContinuousLinearMap.id ℝ E)) = A := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    rfl
  change reparam (pullCylinder θ F t ((chartAt E y).symm (chartAt E y y)))
    (keepTime (chartD y (chartAt E y y))) = _
  rw [(chartAt E y).left_inv (mem_chart_source E y), centerChartD, hid]

private lemma contractChart (θ : Y → Bil E) (F : ℝ × Y → Y)
    (a : Y) (t : ℝ) (z : E) :
    insertTime E (cylinderChart θ F a (t,z)) =
      (insertTime E (pullCylinder θ F t ((chartAt E a).symm z))).comp (chartD a z) := by
  apply ContinuousLinearMap.ext
  intro v
  let A := pullCylinder θ F t ((chartAt E a).symm z)
  change A (1,chartD a z 0) (0,chartD a z v) = A (1,0) (0,chartD a z v)
  rw [map_zero]

/-- The linear coordinate change commutes with the integral. Thus all
local expressions are expressions of the same global covector field. -/
private lemma primitiveChart (θ : Y → Bil E) (F : ℝ × Y → Y)
    (hi : ∀ y : Y, IntervalIntegrable (fun t => insertTime E (pullCylinder θ F t y))
      volume 0 1) (a : Y) :
    oneChart (primitive θ F) a = average (insertTime E ∘ cylinderChart θ F a) := by
  funext z
  let y := (chartAt E a).symm z
  let L := (ContinuousLinearMap.compL ℝ E E ℝ).flip (chartD a z)
  change L (∫ t in (0 : ℝ)..1, insertTime E (pullCylinder θ F t y)) =
    ∫ t in (0 : ℝ)..1, insertTime E (cylinderChart θ F a (t,z))
  simp only [contractChart]
  exact mapIntegral L (hi y)

section RealAtlas

open IsManifold

variable [IsManifold 𝓘(ℝ,E) ∞ Y]

private lemma forwardChart {a y : Y} (h : y ∈ (chartAt E a).source) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E a) y := by
  have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E a) (chartAt E a).source := by
    apply contMDiffOn_chart
  exact hc.contMDiffAt ((chartAt E a).open_source.mem_nhds h)

private lemma inverseChart {a : Y} {z : E} (h : z ∈ (chartAt E a).target) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E a).symm z := by
  have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E a).symm (chartAt E a).target := by
    apply contMDiffOn_chart_symm
  exact hc.contMDiffAt ((chartAt E a).open_target.mem_nhds h)

private lemma smoothTransition {a b : Y} {z : E}
    (hz : z ∈ (chartAt E a).target)
    (hb : (chartAt E a).symm z ∈ (chartAt E b).source) :
    ContDiffAt ℝ ∞ (transition a b) z := by
  exact contMDiffAt_iff_contDiffAt.mp ((forwardChart hb).comp z (inverseChart hz))

private lemma readSmooth {F : ℝ × Y → Y} {a : Y} {p : ℝ × E}
    (hx : p.2 ∈ (chartAt E a).target)
    (hf : ContMDiffAt ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ F
      (p.1,(chartAt E a).symm p.2)) :
    ContinuousAt (readHom F a) p ∧
    ∀ b : Y, readHom F a p ∈ (chartAt E b).source →
      ContDiffAt ℝ ∞ (homCoordinates F a b) p := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × E => q.1) p :=
    (ContinuousLinearMap.fst ℝ ℝ E).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × E => q.2) p :=
    (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contDiffAt
  have hs := (inverseChart hx).comp p (contMDiffAt_iff_contDiffAt.mpr h2)
  have hm := hf.comp p ((contMDiffAt_iff_contDiffAt.mpr h1).prodMk hs)
  refine ⟨hm.continuousAt, ?_⟩
  intro b hb
  exact contMDiffAt_iff_contDiffAt.mp ((forwardChart hb).comp p hm)

private lemma centerSmooth {F : ℝ × Y → Y} {t : ℝ} {y : Y}
    (hf : ContMDiffAt ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ F (t,y)) :
    ContDiffAt ℝ ∞ (homCoordinates F y (F (t,y))) (t,chartAt E y y) := by
  have hy := mem_chart_source E y
  have he := (chartAt E y).left_inv hy
  have hf' : ContMDiffAt ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ F
      (t,(chartAt E y).symm (chartAt E y y)) := by
    rw [he]
    exact hf
  have hb : readHom F y (t,chartAt E y y) ∈ (chartAt E (F (t,y))).source := by
    change F (t,(chartAt E y).symm (chartAt E y y)) ∈ _
    rw [he]
    exact mem_chart_source E (F (t,y))
  exact (readSmooth (F := F) (a := y) (p := (t,chartAt E y y))
    ((chartAt E y).map_source hy) hf').2 (F (t,y)) hb

/-- The chain rule on overlaps identifies the intrinsic differential with
the derivative between any two fixed charts. -/
private lemma transformDerivative {F : ℝ × Y → Y} {a b : Y} {p : ℝ × E}
    (hx : p.2 ∈ (chartAt E a).target)
    (hf : ContMDiffAt ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ F
      (p.1,(chartAt E a).symm p.2))
    (hb : readHom F a p ∈ (chartAt E b).source) :
    (homD (E := E) F p.1 ((chartAt E a).symm p.2)).comp (keepTime (chartD a p.2)) =
      (chartD b (homCoordinates F a b p)).comp (fderiv ℝ (homCoordinates F a b) p) := by
  let y := (chartAt E a).symm p.2
  let z := readHom F a p
  let g : ℝ × E → E := homCoordinates F a b
  let k : ℝ × E → E := homCoordinates F y z
  let l : ℝ × E → ℝ × E := fun q => (q.1,transition a y q.2)
  let r : E → E := transition b z
  have hread := readSmooth (F := F) (a := a) (p := p) hx hf
  have he : (chartAt E b).symm (g p) = z := (chartAt E b).left_inv hb
  have hg : DifferentiableAt ℝ g p := (hread.2 b hb).differentiableAt (by simp)
  have hk : DifferentiableAt ℝ k (l p) := (centerSmooth hf).differentiableAt (by simp)
  have hdest : (chartAt E b).symm (g p) ∈ (chartAt E z).source := by
    rw [he]
    exact mem_chart_source E z
  have hr : DifferentiableAt ℝ r (g p) :=
    (smoothTransition (a := b) (b := z) (z := g p)
      ((chartAt E b).map_source hb) hdest).differentiableAt (by simp)
  have ht : DifferentiableAt ℝ (transition a y) p.2 :=
    (smoothTransition (a := a) (b := y) hx (mem_chart_source E y)).differentiableAt (by simp)
  have hl : HasFDerivAt l (keepTime (chartD a p.2)) p :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.prodMk
      (ht.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt)
  have hsrc : ContinuousAt (fun q : ℝ × E => (chartAt E a).symm q.2) p :=
    (inverseChart hx).continuousAt.comp continuous_snd.continuousAt
  have near : k ∘ l =ᶠ[𝓝 p] r ∘ g := by
    filter_upwards [hsrc ((chartAt E y).open_source.mem_nhds (mem_chart_source E y)),
      hread.1 ((chartAt E b).open_source.mem_nhds hb)] with q hy hz
    change (chartAt E a).symm q.2 ∈ (chartAt E y).source at hy
    change readHom F a q ∈ (chartAt E b).source at hz
    change chartAt E z (F (q.1,(chartAt E y).symm
      (chartAt E y ((chartAt E a).symm q.2)))) =
      chartAt E z ((chartAt E b).symm (chartAt E b (readHom F a q)))
    rw [(chartAt E y).left_inv hy, (chartAt E b).left_inv hz]
    rfl
  have hd : fderiv ℝ (k ∘ l) p = fderiv ℝ (r ∘ g) p := near.fderiv_eq
  have ed : chartD b (g p) = fderiv ℝ r (g p) := by
    unfold chartD
    rw [he]
  change (fderiv ℝ k (l p)).comp (keepTime (chartD a p.2)) =
    (chartD b (g p)).comp (fderiv ℝ g p)
  rw [ed]
  exact (hk.hasFDerivAt.comp p hl).fderiv.symm.trans
    (hd.trans (hr.hasFDerivAt.comp p hg.hasFDerivAt).fderiv)

private lemma cylinderRepresentation (θ : Y → Bil E) {F : ℝ × Y → Y}
    {a b : Y} {p : ℝ × E} (hx : p.2 ∈ (chartAt E a).target)
    (hf : ContMDiffAt ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ F
      (p.1,(chartAt E a).symm p.2))
    (hb : readHom F a p ∈ (chartAt E b).source) :
    cylinderChart θ F a p = modelPull (twoChart θ b) (homCoordinates F a b) p := by
  have he : (chartAt E b).symm (homCoordinates F a b p) = readHom F a p :=
    (chartAt E b).left_inv hb
  change reparam (reparam (θ (readHom F a p))
      (homD F p.1 ((chartAt E a).symm p.2))) (keepTime (chartD a p.2)) =
    reparam (reparam (θ ((chartAt E b).symm (homCoordinates F a b p)))
      (chartD b (homCoordinates F a b p))) (fderiv ℝ (homCoordinates F a b) p)
  rw [reparam_comp, reparam_comp,
    transformDerivative (F := F) (a := a) (b := b) (p := p) hx hf hb, he]

/-- The pullback is locally a pullback between model spaces, so the
coordinate calculation establishes both smoothness and closedness. -/
private lemma smoothClosedCylinder {J : Set ℝ} (hJ : IsOpen J)
    {F : ℝ × Y → Y}
    (hF : ∀ t ∈ J, ∀ y : Y,
      ContMDiffAt ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ F (t,y))
    {θ : Y → Bil E} (hθ : SmoothClosed θ) (a : Y) (p : ℝ × E)
    (ht : p.1 ∈ J) (hx : p.2 ∈ (chartAt E a).target) :
    ContDiffAt ℝ ∞ (cylinderChart θ F a) p ∧ closedAt (cylinderChart θ F a) p := by
  let b := readHom F a p
  let g : ℝ × E → E := homCoordinates F a b
  have hb : readHom F a p ∈ (chartAt E b).source := mem_chart_source E b
  have hr := readSmooth (F := F) (a := a) (p := p) hx (hF p.1 ht _)
  have hg : ContDiffAt ℝ ∞ g p := hr.2 b hb
  have hdom : J ×ˢ (chartAt E a).target ∈ 𝓝 p :=
    (hJ.prod (chartAt E a).open_target).mem_nhds ⟨ht,hx⟩
  have eq : cylinderChart θ F a =ᶠ[𝓝 p] modelPull (twoChart θ b) g := by
    filter_upwards [hdom, hr.1 ((chartAt E b).open_source.mem_nhds hb)] with q hq hq'
    change readHom F a q ∈ (chartAt E b).source at hq'
    exact cylinderRepresentation θ (F := F) (a := a) (b := b) (p := q)
      hq.2 (hF q.1 hq.1 _) hq'
  obtain ⟨halt, hcoeff⟩ := hθ
  have hm : g p ∈ (chartAt E b).target := (chartAt E b).map_source hb
  obtain ⟨ha,hc⟩ := hcoeff b (g p) hm
  have hskew : ∀ u v : E, twoChart θ b (g p) u v = -(twoChart θ b (g p) v u) := by
    intro u v
    exact halt ((chartAt E b).symm (g p)) (chartD b (g p) u) (chartD b (g p) v)
  refine ⟨(smoothModelPull ha hg).congr_of_eventuallyEq eq, ?_⟩
  have hd : fderiv ℝ (cylinderChart θ F a) p =
      fderiv ℝ (modelPull (twoChart θ b) g) p := eq.fderiv_eq
  intro u v w
  rw [hd]
  exact closedModelPull ha hg hskew hc u v w

/-- Restriction to the tangent space of a time slice is exactly pullback
by the corresponding map from Y to Y. -/
private lemma spatialPart (θ : Y → Bil E) {F : ℝ × Y → Y} {t : ℝ} {y : Y}
    (hf : ContMDiffAt ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ F (t,y)) (u v : E) :
    pullCylinder θ F t y (0,u) (0,v) = pullTwo θ (fun z => F (t,z)) y u v := by
  let c := chartAt E y y
  have hd : fderiv ℝ (fun z : E => chartAt E (F (t,y))
      (F (t,(chartAt E y).symm z))) c =
      (homD (E := E) F t y).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (((centerSmooth hf).differentiableAt (by simp)).hasFDerivAt.comp c
      (spaceLine t c)).fderiv
  change pullCylinder θ F t y (0,u) (0,v) =
    reparam (θ (F (t,y))) (fderiv ℝ (fun z : E => chartAt E (F (t,y))
      (F (t,(chartAt E y).symm z))) c) u v
  rw [hd]
  rfl

/-- The result on a finite-dimensional smooth real manifold.
The construction works on any open neighborhood of the time segment. -/
theorem primitiveOnRealManifold [FiniteDimensional ℝ E] {J : Set ℝ}
    (hJ : IsOpen J) (h01 : Icc (0 : ℝ) 1 ⊆ J) {F : ℝ × Y → Y}
    (hF : ∀ t ∈ J, ∀ y : Y,
      ContMDiffAt ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ F (t,y))
    {θ : Y → Bil E} (hθ : SmoothClosed θ) :
    (∀ (y : Y) (v : E), primitive θ F y v =
      ∫ t in (0 : ℝ)..1, pullCylinder θ F t y (1,0) (0,v)) ∧
    SmoothOne (primitive θ F) ∧
    exteriorOne (primitive θ F) =
      pullTwo θ (fun y => F (1,y)) - pullTwo θ (fun y => F (0,y)) := by
  have hseg : uIcc (0 : ℝ) 1 ⊆ J := by
    rw [uIcc_of_le zero_le_one]
    exact h01
  have hzero : (0 : ℝ) ∈ J := h01 ⟨le_rfl,zero_le_one⟩
  have hone : (1 : ℝ) ∈ J := h01 ⟨zero_le_one,le_rfl⟩
  have hΩ (a : Y) (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1)
      (x : E) (hx : x ∈ (chartAt E a).target) :
      ContDiffAt ℝ ∞ (cylinderChart θ F a) (t,x) ∧
      closedAt (cylinderChart θ F a) (t,x) :=
    smoothClosedCylinder hJ hF hθ a (t,x) (hseg ht) hx
  have hi (y : Y) : IntervalIntegrable
      (fun t => insertTime E (pullCylinder θ F t y)) volume 0 1 := by
    have hm := (chartAt E y).map_source (mem_chart_source E y)
    have hc : ContinuousOn
        (fun t => insertTime E (cylinderChart θ F y (t,chartAt E y y)))
        (uIcc (0 : ℝ) 1) :=
      timeContinuous (insertTime E ∘ cylinderChart θ F y) (chartAt E y y)
        (fun t ht => (insertTime E).continuous.continuousAt.comp
          (hΩ y t ht _ hm).1.continuousAt)
    have hc' : ContinuousOn (fun t => insertTime E (pullCylinder θ F t y))
        (uIcc (0 : ℝ) 1) := by
      simpa only [cylinderAtCenter] using hc
    exact hc'.intervalIntegrable
  have hpatch := fun a : Y => integrateCylinder (chartAt E a).open_target
    (cylinderChart θ F a) (hΩ a)
  refine ⟨?_, ?_, ?_⟩
  · intro y v
    exact mapIntegral (ContinuousLinearMap.apply ℝ ℝ v) (hi y)
  · intro a x hx
    rw [primitiveChart θ F hi a]
    exact ((hpatch a).1 x hx).contDiffAt ((chartAt E a).open_target.mem_nhds hx)
  · funext y
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ (oneChart (primitive θ F) y) (chartAt E y y) u v -
      fderiv ℝ (oneChart (primitive θ F) y) (chartAt E y y) v u =
      pullTwo θ (fun z => F (1,z)) y u v - pullTwo θ (fun z => F (0,z)) y u v
    rw [primitiveChart θ F hi y]
    have he := (hpatch y).2 (chartAt E y y)
      ((chartAt E y).map_source (mem_chart_source E y)) u v
    rw [cylinderAtCenter, cylinderAtCenter,
      spatialPart θ (hF 1 hone y) u v, spatialPart θ (hF 0 hzero y) u v] at he
    exact he

end RealAtlas

/-- Homotopy primitive on the underlying real manifold of the complex
Kähler model. The imported underlying-real-manifold theorem supplies its
smooth real structure. The three conclusions give the contraction integral,
global smoothness, and the identity dβ = F₁*θ − F₀*θ. -/
theorem smoothGlobalPrimitive [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 Y]
    (J : Set ℝ) (_interval : Set.OrdConnected J) (hJ : IsOpen J)
    (h01 : Icc (0 : ℝ) 1 ⊆ J) (F : ℝ × Y → Y)
    (hF : ContMDiffOn ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ F
      (J ×ˢ (univ : Set Y)))
    (θ : Y → Bil E) (hθ : SmoothClosed θ) :
    ∃ β : Y → (E →L[ℝ] ℝ),
      (∀ (y : Y) (v : E), β y v =
        ∫ t in (0 : ℝ)..1, pullCylinder θ F t y (1,0) (0,v)) ∧
      SmoothOne β ∧
      exteriorOne β = pullTwo θ (fun y => F (1,y)) - pullTwo θ (fun y => F (0,y)) := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : IsManifold 𝓘(ℝ,E) ∞ Y :=
    NonlinearHodge.PaperGeometry.Submersion.underlyingRealManifold (E := E) (X := Y)
  have ho : IsOpen (J ×ˢ (univ : Set Y)) := hJ.prod isOpen_univ
  have hf (t : ℝ) (ht : t ∈ J) (y : Y) :
      ContMDiffAt ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ F (t,y) :=
    hF.contMDiffAt (ho.mem_nhds
      (show (t,y) ∈ J ×ˢ (univ : Set Y) from ⟨ht,mem_univ y⟩))
  exact ⟨primitive θ F, primitiveOnRealManifold hJ h01 hf hθ⟩

end NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive

end