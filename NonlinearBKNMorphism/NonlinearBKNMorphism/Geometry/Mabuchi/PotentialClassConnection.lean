import NonlinearBKNMorphism.Geometry.Mabuchi.PotentialClassKernel
import NonlinearBKNMorphism.Geometry.Mabuchi.MabuchiDerivativeOnPotentials
import NonlinearBKNMorphism.Geometry.Mabuchi.InducedOrbitGeodesics
/-!
Transport, the kernel and torsion in the smooth global potential model.
The form class used here is the one constructed for the orbit, with no
singular-period witnesses. Potentials, pairing and covariant derivative
are precisely those of PotentialConnection.
-/
noncomputable section
open Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
namespace ComplexFiberBundle.Geometry.Mabuchi.ClassGeometry
open IntegralTransport PotentialConnection InducedOrbit
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [T2Space Y] [CompactSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

variable {p q : Y → ℝ} {ref A : Forms n Y}
private lemma differenceKernel (hp : SmoothPotential (n := n) p)
    (hq : SmoothPotential (n := n) q) (he : SameTangent (n := n) p q) :
    ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b : Coord n,
      2 * ddc (p - q) c z a b = 0 := by
  intro c z hz a b
  rw [realDDC_sub hp hq c z hz a b,he c z hz a b,sub_self]

/-- The kernel is componentwise constant. Global centering selects a unique
    representative on a connected fiber. -/
theorem compareNormal (hA : PotentialClass ref A) (hp : NormalAt A p) (hq : NormalAt A q)
    (he : SameTangent (n := n) p q) :
    (∀ x : Y, ∀ y ∈ connectedComponent x, p y - q y = p x - q x) ∧
    (ConnectedSpace Y → p = q) := by
  have hk := kernelFromKahler A hA.2.1 (p - q) (smoothSub hp.1 hq.1)
  have h0 := differenceKernel hp.1 hq.1 he
  refine ⟨hk.1.mp h0,?_⟩
  intro hc
  letI : ConnectedSpace Y := hc
  have hi : (∫ y, (p - q) y ∂dV A) = 0 := by
    change (∫ y, p y - q y ∂dV A) = 0
    rw [integral_sub (continuous_integrable hA.2.1 hp.1.1)
      (continuous_integrable hA.2.1 hq.1.1),hp.2,hq.2,sub_self]
  funext y
  apply sub_eq_zero.mp
  have hy := (hk.2 h0 y).2 y mem_connectedComponent
  have hu : connectedComponent y = Set.univ := by
    have hU : IsPreconnected (Set.univ : Set Y) :=
      (inferInstance : PreconnectedSpace Y).1
    exact Set.Subset.antisymm (Set.subset_univ _)
      (hU.subset_connectedComponent (Set.mem_univ y))
  rw [hu,Measure.restrict_univ,hi,zero_div] at hy
  exact hy

/-- The first differential is independent of the potential chosen to
    represent a tangent form, including on disconnected fibers. -/
theorem sameDifferential (hA : PotentialClass ref A) (hp : SmoothPotential (n := n) p)
    (hq : SmoothPotential (n := n) q) (he : SameTangent (n := n) p q)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    fderiv ℝ (p ∘ c.param) z = fderiv ℝ (q ∘ c.param) z := by
  have hk := (kernelFromKahler A hA.2.1 (p - q) (smoothSub hp hq)).1.mp
    (differenceKernel hp hq he)
  obtain ⟨r,hr,hrd⟩ := Metric.mem_nhds_iff.mp (c.openDom.mem_nhds hz)
  have hcont : ContinuousOn c.param (Metric.ball z r) :=
    fun x hx => (c.hol x (hrd hx)).continuousAt.continuousWithinAt
  have hconn : IsPreconnected (c.param '' Metric.ball z r) :=
    (convex_ball z r).isPreconnected.image c.param hcont
  have hs : c.param '' Metric.ball z r ⊆ connectedComponent (c.param z) :=
    hconn.subset_connectedComponent ⟨z,Metric.mem_ball_self hr,rfl⟩
  have hlocal : (p ∘ c.param) =ᶠ[𝓝 z]
      (fun x => (p (c.param z) - q (c.param z)) + (q ∘ c.param) x) := by
    filter_upwards [Metric.ball_mem_nhds z hr] with x hx
    have h := hk (c.param z) (c.param x) (hs ⟨x,hx,rfl⟩)
    change p (c.param x) - q (c.param x) = p (c.param z) - q (c.param z) at h
    exact sub_eq_iff_eq_add.mp h
  rw [hlocal.fderiv_eq]
  exact ((patchDiff hq c z hz).hasFDerivAt.const_add _).fderiv


/-- A smooth curve of forms in the fixed Kähler class, together with
    its centered velocity potential for the real ddᶜ convention. -/
structure FormCurve (ref : Forms n Y) (T : Set ℝ) (A : ℝ → Forms n Y)
    (u : ℝ → Y → ℝ) : Prop where
  inClass : ∀ s ∈ T, PotentialClass ref (A s)
  regular : ∀ c : Patch n Y, ContDiffOn ℝ ∞
    (fun p : ℝ × Coord n => A p.1 c p.2) (T ×ˢ c.dom)
  velocity : ∀ s ∈ T, NormalAt (A s) (u s)
  rate : ∀ s ∈ T, ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b : Coord n,
    HasDerivAt (fun r => A r c z a b) (2 * ddc (u s) c z a b) s

variable {ref : Forms n Y} {T : Set ℝ} {A : ℝ → Forms n Y}
  {u v w : ℝ → Y → ℝ} {t : ℝ}

/-- The gradient and its contraction with the Kähler form are obtained
    from the volume variation theorem along the given curve. -/
theorem curveFacts (h : FormCurve ref T A u) (ht : t ∈ T) :
    FirstVariation A (u t) t ∧
    ∀ (c : Patch n Y) z, z ∈ c.dom →
      (∀ a b : Coord n, metricOf n (A t c z) a b = metricOf n (A t c z) b a) ∧
      metricOf n (A t c z) (field (A t) (u t) c z) = fderiv ℝ (u t ∘ c.param) z := by
  have hd := (variationFromKahler T A u (fun s hs => (h.inClass s hs).2.1) h.regular
    (fun s hs => (h.velocity s hs).1) (fun s hs => (h.velocity s hs).2)
    h.rate).2.2 t ht
  refine ⟨⟨(h.inClass t ht).2.1,(h.velocity t ht).1,?_,?_⟩,?_⟩
  · intro c z hz
    exact (hd c z hz).2.2.1
  · intro c z hz
    exact (hd c z hz).2.2.2.2.1
  · intro c z hz
    exact ⟨(hd c z hz).1,(hd c z hz).2.1⟩

private theorem integralRule (h : FormCurve ref T A u)
    (hv : SmoothAlong (n := n) T v) (ht : T ∈ 𝓝 t) :
    HasDerivAt (fun s => ∫ y, v s y ∂dV (A s))
      (∫ y, covariant gradientAction A u v t y ∂dV (A t)) t :=
  integralFromKahler T A u v (fun s hs => (h.inClass s hs).2.1) h.regular
    (fun s hs => (h.velocity s hs).1) (fun s hs => (h.velocity s hs).2)
    h.rate hv t ht

theorem correctionSmooth (h : FormCurve ref T A u) (ht : t ∈ T)
    {q : Y → ℝ} (hq : SmoothPotential (n := n) q) :
    SmoothPotential (n := n) (gradientAction (A t) (u t) q) := by
  have hv := (curveFacts h ht).1
  apply smoothFromPatches
  intro c z hz
  have hd := dSmooth ((hq.2 c).contDiffAt (c.openDom.mem_nhds hz))
  apply (hd.clm_apply (gradSmooth hv c hz)).congr_of_eventuallyEq
  filter_upwards [c.openDom.mem_nhds hz] with x hx
  exact action_in_chart hv (patchDiff hq) c hx

/-- Changing either lift by an element of the kernel has no effect. -/
theorem gradientRespects {G : Forms n Y} {p p' q q' : Y → ℝ}
    (hG : PotentialClass ref G) (hp : SmoothPotential (n := n) p)
    (hp' : SmoothPotential (n := n) p') (hq : SmoothPotential (n := n) q)
    (hq' : SmoothPotential (n := n) q') (he : SameTangent (n := n) p p')
    (hf : SameTangent (n := n) q q') :
    gradientAction G p q = gradientAction G p' q' := by
  funext y
  let c := selectedChart n y
  let z := reader c y
  have hy : y ∈ chartSet c := selected_mem _
  have hz : z ∈ c.dom := (readSpec c hy).1
  change fderiv ℝ (q ∘ c.param) z ((metricOf n (G c z)).inverse
    (fderiv ℝ (p ∘ c.param) z)) = _
  rw [sameDifferential hG hp hp' he c z hz,
    sameDifferential hG hq hq' hf c z hz] <;> rfl

/-- Two velocities at the same form give the same scalar correction
    when their roles are interchanged, by symmetry of the Riemannian metric. -/
theorem gradientSymmetric {S : Set ℝ} {C : ℝ → Forms n Y}
    {v' : ℝ → Y → ℝ} {s : ℝ} (h : FormCurve ref T A u)
    (k : FormCurve ref S C v') (ht : t ∈ T) (hs : s ∈ S) (he : A t = C s) :
    gradientAction (A t) (u t) (v' s) = gradientAction (A t) (v' s) (u t) := by
  have hp := (curveFacts h ht).2
  have hq := (curveFacts k hs).2
  rw [← he] at hq
  funext y
  let c := selectedChart n y
  let z := reader c y
  have hy : y ∈ chartSet c := selected_mem _
  have hz : z ∈ c.dom := (readSpec c hy).1
  let X := field (A t) (u t) c z
  let Z := field (A t) (v' s) c z
  change fderiv ℝ (v' s ∘ c.param) z X = fderiv ℝ (u t ∘ c.param) z Z
  exact (DFunLike.congr_fun (hq c z hz).2 X).symm.trans
    (((hp c z hz).1 Z X).trans (DFunLike.congr_fun (hp c z hz).2 Z))

/-- Differentiating the zero-mean constraint gives the zero mean of Dv. -/
theorem normalCovariant (h : FormCurve ref T A u) (hv : TangentAlong T A v)
    (ht : T ∈ 𝓝 t) : NormalAt (A t) (covariant gradientAction A u v t) := by
  have ht' : t ∈ T := mem_of_mem_nhds ht
  refine ⟨smoothSub (smoothTime hv.1 ht)
    (correctionSmooth h ht' (smoothSlice hv.1 ht)),?_⟩
  have hi := integralRule h hv.1 ht
  have hc : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const _ _
  apply hi.unique
  apply hc.congr_of_eventuallyEq
  filter_upwards [ht] with s hs
  exact hv.2 s hs

/-- The potential rule represents the derivative in the space of forms. -/
theorem formDerivative (h : FormCurve ref T A u) (hv : TangentAlong T A v)
    (ht : T ∈ 𝓝 t) : RepresentsCovariantDerivative gradientAction A u v t
      (covariant gradientAction A u v t) := by
  refine ⟨normalCovariant h hv ht,?_⟩
  intro c z hz a b
  have hc := correctionSmooth h (mem_of_mem_nhds ht) (smoothSlice hv.1 ht)
  unfold covariant
  rw [realDDC_sub (smoothTime hv.1 ht) hc c z hz a b,sub_add_cancel]
  exact hasDerivAt_realDDC hv.1 ht c z hz a b

private lemma gradientProduct (G : Forms n Y) (r : Y → ℝ) {p q : Y → ℝ}
    (hp : SmoothPotential (n := n) p) (hq : SmoothPotential (n := n) q) (y : Y) :
    gradientAction G r (fun x => p x * q x) y =
      gradientAction G r p y * q y + p y * gradientAction G r q y := by
  let c := selectedChart n y
  let z := reader c y
  let W := field G r c z
  have hy : y ∈ chartSet c := selected_mem _
  have hz : z ∈ c.dom := (readSpec c hy).1
  have he : c.param z = y := (readSpec c hy).2.1
  have hf := patchDiff hp c z hz
  have hg := patchDiff hq c z hz
  have hd := (lineD (hf.mul hg) W).unique ((lineD hf W).mul (lineD hg W))
  change fderiv ℝ ((p ∘ c.param) * (q ∘ c.param)) z W =
    fderiv ℝ (p ∘ c.param) z W * q y + p y * fderiv ℝ (q ∘ c.param) z W
  simpa only [zero_smul,add_zero,Function.comp_apply,Pi.mul_apply,he] using hd

/-- Apply Kähler integral transport to the product of two potentials.
    The spatial product rule splits its correction into the two terms
    of metric compatibility. -/
theorem metricRule (h : FormCurve ref T A u) (hv : SmoothAlong (n := n) T v)
    (hw : SmoothAlong (n := n) T w) (ht : T ∈ 𝓝 t) :
    HasDerivAt (fun s => potentialMetric (A s) (v s) (w s))
      (potentialMetric (A t) (covariant gradientAction A u v t) (w t) +
       potentialMetric (A t) (v t) (covariant gradientAction A u w t)) t := by
  let p : ℝ → Y → ℝ := fun s y => v s y * w s y
  have hp : SmoothAlong (n := n) T p := fun c => (hv c).mul (hw c)
  have ht' : t ∈ T := mem_of_mem_nhds ht
  have hk := (h.inClass t ht').2.1
  have hv0 := smoothSlice hv ht
  have hw0 := smoothSlice hw ht
  have hdv : SmoothPotential (n := n) (covariant gradientAction A u v t) :=
    smoothSub (smoothTime hv ht) (correctionSmooth h ht' hv0)
  have hdw : SmoothPotential (n := n) (covariant gradientAction A u w t) :=
    smoothSub (smoothTime hw ht) (correctionSmooth h ht' hw0)
  have he : covariant gradientAction A u p t = fun y =>
      covariant gradientAction A u v t y * w t y +
      v t y * covariant gradientAction A u w t y := by
    funext y
    have hd := ((timeAt hv ht y).mul (timeAt hw ht y)).deriv
    change deriv ((fun s : ℝ => v s y) * (fun s : ℝ => w s y)) t -
      gradientAction (A t) (u t) (fun x => v t x * w t x) y = _
    rw [hd,gradientProduct (A t) (u t) hv0 hw0 y]
    simp only [covariant,Pi.sub_apply,timePotential]
    ring
  have h1 : Integrable (fun y => covariant gradientAction A u v t y * w t y)
      (dV (A t)) := continuous_integrable hk (hdv.1.mul hw0.1)
  have h2 : Integrable (fun y => v t y * covariant gradientAction A u w t y)
      (dV (A t)) := continuous_integrable hk (hv0.1.mul hdw.1)
  have hi := integralRule h hp ht
  rw [he,integral_add h1 h2] at hi
  exact hi

/-- A two-parameter variation. The two velocities represent the partial
    derivatives of the form. Only the cross-parameter regularity needed
    for differentiating those velocities is required. -/
structure FormSurface (ref : Forms n Y) (S T : Set ℝ)
    (A : ℝ → ℝ → Forms n Y) (u v : ℝ → ℝ → Y → ℝ) : Prop where
  openS : IsOpen S
  openT : IsOpen T
  ds : ∀ t ∈ T, FormCurve ref S (fun s => A s t) (fun s => u s t)
  dt : ∀ s ∈ S, FormCurve ref T (A s) (v s)
  vs : ∀ t ∈ T, SmoothAlong (n := n) S (fun s => v s t)
  ut : ∀ s ∈ S, SmoothAlong (n := n) T (u s)
  regular : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b : Coord n,
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => A p.1 p.2 c z a b) (S ×ˢ T)

/-- Equality of mixed derivatives of the Kähler forms gives equality
    of ddᶜ of the cross derivatives of the two velocity potentials. -/
theorem mixedVelocities {ref : Forms n Y} {S T : Set ℝ}
    {A : ℝ → ℝ → Forms n Y} {u v : ℝ → ℝ → Y → ℝ}
    (H : FormSurface ref S T A u v) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ T) :
    SameTangent (n := n) (timePotential (fun x => v x t) s)
      (timePotential (u s) t) := by
  intro c z hz a b
  let F : ℝ → ℝ → ℝ := fun x y => A x y c z a b
  have ex : (fun x => deriv (F x) t) =ᶠ[𝓝 s]
      (fun x => 2 * ddc (v x t) c z a b) := by
    filter_upwards [H.openS.mem_nhds hs] with x hx
    exact ((H.dt x hx).rate t ht c z hz a b).deriv
  have ey : (fun y => deriv (fun x => F x y) s) =ᶠ[𝓝 t]
      (fun y => 2 * ddc (u s y) c z a b) := by
    filter_upwards [H.openT.mem_nhds ht] with y hy
    exact ((H.ds y hy).rate s hs c z hz a b).deriv
  have hm := mixedTimes (R := F) H.openS H.openT (H.regular c z hz a b) hs ht
  have hx := hasDerivAt_realDDC (H.vs t ht) (H.openS.mem_nhds hs) c z hz a b
  have hy := hasDerivAt_realDDC (H.ut s hs) (H.openT.mem_nhds ht) c z hz a b
  exact hx.deriv.symm.trans
    (ex.deriv_eq.symm.trans (hm.trans (ey.deriv_eq.trans hy.deriv)))

/-- The torsion test in commuting coordinates on a smooth surface.
    Its first conclusion is equality as tangent forms. -/
def TorsionFree (ref : Forms n Y) (B : Correction n Y) : Prop :=
  ∀ (S T : Set ℝ) (A : ℝ → ℝ → Forms n Y) (u v : ℝ → ℝ → Y → ℝ),
    FormSurface ref S T A u v → ∀ s ∈ S, ∀ t ∈ T,
      let p := covariant B (fun x => A x t) (fun x => u x t) (fun x => v x t) s
      let q := covariant B (A s) (v s) (u s) t
      SameTangent (n := n) p q ∧ (ConnectedSpace Y → p = q)

theorem gradientTorsionFree (ref : Forms n Y) : TorsionFree ref gradientAction := by
  intro S T A u v H s hs t ht
  let p := covariant gradientAction (fun x => A x t) (fun x => u x t)
    (fun x => v x t) s
  let q := covariant gradientAction (A s) (v s) (u s) t
  change SameTangent (n := n) p q ∧ (ConnectedSpace Y → p = q)
  have hs' := H.openS.mem_nhds hs
  have ht' := H.openT.mem_nhds ht
  have hv : TangentAlong S (fun x => A x t) (fun x => v x t) :=
    ⟨H.vs t ht,fun x hx => ((H.dt x hx).velocity t ht).2⟩
  have hu : TangentAlong T (A s) (u s) :=
    ⟨H.ut s hs,fun y hy => ((H.ds y hy).velocity s hs).2⟩
  have hp : NormalAt (A s t) p := normalCovariant (H.ds t ht) hv hs'
  have hq : NormalAt (A s t) q := normalCovariant (H.dt s hs) hu ht'
  have hsym : gradientAction (A s t) (u s t) (v s t) =
      gradientAction (A s t) (v s t) (u s t) :=
    gradientSymmetric (T := S) (S := T) (A := fun x => A x t) (C := A s)
      (u := fun x => u x t) (v' := v s) (t := s) (s := t)
      (H.ds t ht) (H.dt s hs) hs ht rfl
  have hc := correctionSmooth (H.dt s hs) ht ((H.ds t ht).velocity s hs).1
  have he : SameTangent (n := n) p q := by
    intro c z hz a b
    change 2 * ddc (timePotential (fun x => v x t) s -
        gradientAction (A s t) (u s t) (v s t)) c z a b =
      2 * ddc (timePotential (u s) t -
        gradientAction (A s t) (v s t) (u s t)) c z a b
    rw [hsym,realDDC_sub (smoothTime (H.vs t ht) hs') hc c z hz a b,
      realDDC_sub (smoothTime (H.ut s hs) ht') hc c z hz a b,
      mixedVelocities H hs ht c z hz a b]
  exact ⟨he,(compareNormal ((H.dt s hs).inClass t ht) hp hq he).2⟩

end ComplexFiberBundle.Geometry.Mabuchi.ClassGeometry
end
