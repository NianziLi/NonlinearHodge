import NonlinearBKNMorphism.Geometry.Mabuchi.PotentialTimeCalculus

noncomputable section

open Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport

namespace ComplexFiberBundle.Geometry.Mabuchi.PotentialConnection

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

/- Li–Sheng, arXiv:2602.13838v3, §5, near Proposition 5.27.
   In the affine coordinates given by Kähler forms the connection term
   has a minus sign. The two applications of integral transport below
   give preservation of centering and differentiation of the L² metric. -/

abbrev Correction (n : ℕ) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] :=
  Forms n Y → (Y → ℝ) → (Y → ℝ) → Y → ℝ

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [T2Space Y] [CompactSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

/-- A smooth curve of forms in the fixed Kähler class, together with
    its centered velocity potential for the real ddᶜ convention. -/
structure FormCurve (ref : Forms n Y) (T : Set ℝ) (A : ℝ → Forms n Y)
    (u : ℝ → Y → ℝ) : Prop where
  inClass : ∀ s ∈ T, H0 ref (A s)
  regular : ∀ c : Patch n Y, ContDiffOn ℝ ∞
    (fun p : ℝ × Coord n => A p.1 c p.2) (T ×ˢ c.dom)
  velocity : ∀ s ∈ T, NormalAt (A s) (u s)
  rate : ∀ s ∈ T, ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b : Coord n,
    HasDerivAt (fun r => A r c z a b) (2 * ddc (u s) c z a b) s

def TangentAlong (T : Set ℝ) (A : ℝ → Forms n Y) (v : ℝ → Y → ℝ) : Prop :=
  SmoothAlong (n := n) T v ∧ ∀ s ∈ T, (∫ y, v s y ∂dV (A s)) = 0

def potentialMetric (A : Forms n Y) (p q : Y → ℝ) : ℝ :=
  ∫ y, p y * q y ∂dV A

/-- A first-order rule in affine potential coordinates, with correction B. -/
def covariant (B : Correction n Y) (A : ℝ → Forms n Y)
    (u v : ℝ → Y → ℝ) (t : ℝ) : Y → ℝ :=
  timePotential v t - B (A t) (u t) (v t)

/-- The equation in tangent forms defining a centered representative of
    the derivative. It differentiates the coefficients of ddᶜv itself. -/
def RepresentsCovariantDerivative (B : Correction n Y) (A : ℝ → Forms n Y)
    (u v : ℝ → Y → ℝ) (t : ℝ) (q : Y → ℝ) : Prop :=
  NormalAt (A t) q ∧ ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b : Coord n,
    HasDerivAt (fun s => 2 * ddc (v s) c z a b)
      (2 * ddc q c z a b + 2 * ddc (B (A t) (u t) (v t)) c z a b) t

def BilinearCorrection (B : Correction n Y) : Prop :=
  ∀ (A : Forms n Y) (p q r : Y → ℝ) (a : ℝ),
    SmoothPotential (n := n) p → SmoothPotential (n := n) q →
    (B A (fun y => a * p y + q y) r = fun y => a * B A p r y + B A q r y) ∧
    (B A r (fun y => a * p y + q y) = fun y => a * B A r p y + B A r q y)

variable {ref : Forms n Y} {T : Set ℝ} {A : ℝ → Forms n Y}
  {u v w : ℝ → Y → ℝ} {t : ℝ}

/-- The gradient and its contraction with the Kähler form are obtained
    from the volume variation theorem along the given curve. -/
theorem curveFacts (h : FormCurve ref T A u) (ht : t ∈ T) :
    FirstVariation A (u t) t ∧
    ∀ (c : Patch n Y) z, z ∈ c.dom →
      (∀ a b : Coord n, metricOf n (A t c z) a b = metricOf n (A t c z) b a) ∧
      metricOf n (A t c z) (field (A t) (u t) c z) = fderiv ℝ (u t ∘ c.param) z := by
  have hd := (variationOfKahlerVolume T ref A u h.inClass h.regular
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
  hasDerivAt_kahlerIntegral T ref A u v h.inClass h.regular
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

/-- The connection correction is bilinear in first spatial differentials. -/
theorem gradientBilinear : BilinearCorrection (n := n) (Y := Y) gradientAction := by
  intro G p q r a hp hq
  have hd (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
      fderiv ℝ ((fun y => a * p y + q y) ∘ c.param) z =
        a • fderiv ℝ (p ∘ c.param) z + fderiv ℝ (q ∘ c.param) z := by
    exact (((patchDiff hp c z hz).hasFDerivAt.const_smul a).add
      (patchDiff hq c z hz).hasFDerivAt).fderiv
  constructor
  · funext y
    let c := selectedChart n y
    let z := reader c y
    have hy : y ∈ chartSet c := selected_mem _
    have hz : z ∈ c.dom := (readSpec c hy).1
    change fderiv ℝ (r ∘ c.param) z ((metricOf n (G c z)).inverse
      (fderiv ℝ ((fun x => a * p x + q x) ∘ c.param) z)) = _
    rw [hd c z hz,map_add,map_smul,map_add,map_smul,smul_eq_mul] <;> rfl
  · funext y
    let c := selectedChart n y
    let z := reader c y
    have hy : y ∈ chartSet c := selected_mem _
    have hz : z ∈ c.dom := (readSpec c hy).1
    change fderiv ℝ ((fun x => a * p x + q x) ∘ c.param) z (field G r c z) = _
    rw [hd c z hz,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul] <;> rfl

/-- Changing either lift by an element of the kernel has no effect. -/
theorem gradientRespects {G : Forms n Y} {p p' q q' : Y → ℝ}
    (hG : H0 ref G) (hp : SmoothPotential (n := n) p)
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

/-- The scalar Leibniz rule, including additivity in the differentiated field. -/
theorem covariantLeibniz {B : Correction n Y} (hb : BilinearCorrection B)
    (A : ℝ → Forms n Y) (u : ℝ → Y → ℝ) (hv : SmoothAlong (n := n) T v)
    (hw : SmoothAlong (n := n) T w) (ht : T ∈ 𝓝 t)
    (a : ℝ → ℝ) (ha : DifferentiableAt ℝ a t) :
    covariant B A u (fun s y => a s * v s y + w s y) t =
      fun y => deriv a t * v t y + a t * covariant B A u v t y +
        covariant B A u w t y := by
  have hl := (hb (A t) (v t) (w t) (u t) (a t)
    (smoothSlice hv ht) (smoothSlice hw ht)).2
  funext y
  have hd := ((ha.hasDerivAt.mul (timeAt hv ht y)).add (timeAt hw ht y)).deriv
  change deriv ((a * (fun s : ℝ => v s y)) + (fun s : ℝ => w s y)) t -
    B (A t) (u t) (fun x => a t * v t x + w t x) y = _
  rw [hd,hl]
  simp only [covariant,Pi.sub_apply,timePotential]
  ring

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

theorem compareRepresentatives {B : Correction n Y} {p q : Y → ℝ}
    (hA : H0 ref (A t)) (hp : RepresentsCovariantDerivative B A u v t p)
    (hq : RepresentsCovariantDerivative B A u v t q) :
    (∀ x : Y, ∀ y ∈ connectedComponent x, p y - q y = p x - q x) ∧
    (ConnectedSpace Y → p = q) := by
  apply compareNormal hA hp.1 hq.1
  intro c z hz a b
  exact add_right_cancel ((hp.2 c z hz a b).unique (hq.2 c z hz a b))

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

end ComplexFiberBundle.Geometry.Mabuchi.PotentialConnection
end
