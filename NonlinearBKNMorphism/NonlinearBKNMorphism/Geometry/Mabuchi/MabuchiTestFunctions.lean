import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerGradientInCharts

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport

set_option maxHeartbeats 2400000

/- Local transport for arbitrary real test families. Expanding the
   divergence of fρW accounts for both the derivative of the density
   and the spatial derivative of the test function. -/

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

/-- Joint smoothness tested on the covering by smooth parametrizations. -/
def TestFamily (T : Set ℝ) (f : ℝ → Y → ℝ) : Prop :=
  ∀ s ∈ T, ∀ (c : Patch n Y), SmoothPatch c → ∀ z ∈ c.dom,
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => f p.1 (c.param p.2)) (s,z)

def SmoothDensities (T : Set ℝ) (om : ℝ → Forms n Y) : Prop :=
  ∀ s ∈ T, ∀ (c : Patch n Y) x, x ∈ realDom c →
    ContDiffAt ℝ ∞ (fun p : ℝ × RealCoord n => rho (om p.1) c p.2) (s,x)

def realLift (f : ℝ → Y → ℝ) (c : Patch n Y) (p : ℝ × RealCoord n) : ℝ :=
  f p.1 (paramR c p.2)

variable {T : Set ℝ} {t : ℝ} {f g : ℝ → Y → ℝ}
  {om : ℝ → Forms n Y} {u : Y → ℝ}

lemma familySub (hf : TestFamily (n := n) T f) (hg : TestFamily (n := n) T g) :
    TestFamily (n := n) T (fun s y => f s y - g s y) :=
  fun s hs c hreg z hz => (hf s hs c hreg z hz).sub (hg s hs c hreg z hz)

lemma timeAxesSmooth (p : ℝ × RealCoord n) :
    ContDiffAt ℝ ∞ (fun q : ℝ × RealCoord n => (q.1,realAxes n q.2)) p :=
  contDiffAt_fst.prodMk ((clmAt (realAxes n).toContinuousLinearMap _).comp p contDiffAt_snd)

lemma liftSmooth (hf : TestFamily (n := n) T f) (ht : t ∈ T) (c : Patch n Y)
    (hreg : SmoothPatch c) {x : RealCoord n} (hx : x ∈ realDom c) :
    ContDiffAt ℝ ∞ (realLift f c) (t,x) := by
  have h := hf t ht c hreg (realAxes n x) hx
  have hc := h.comp (t,x) (timeAxesSmooth (n := n) (t,x))
  exact hc

/-- Arbitrary project patches suffice for evaluating the first spatial
    differential, by the differentiable transition to a smooth chart. -/
lemma spatialDiff (hf : TestFamily (n := n) T f) (ht : t ∈ T)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    DifferentiableAt ℝ (f t ∘ c.param) z := by
  obtain ⟨d,hd,hy⟩ := smoothPatchCover (n := n) (c.param z)
  obtain ⟨hdom,hg,he⟩ := transition_data c d hz hy
  have hfd : DifferentiableAt ℝ (f t ∘ d.param) (changeParam c d z) :=
    (sliceSmooth (hf t ht d hd _ hdom)).differentiableAt (by simp)
  have hcomp := hfd.hasFDerivAt.comp z (hg.restrictScalars ℝ).hasFDerivAt
  have heq : f t ∘ c.param =ᶠ[𝓝 z] (f t ∘ d.param) ∘ changeParam c d :=
    he.mono fun w hw => congrArg (f t) hw
  exact (hcomp.congr_of_eventuallyEq heq).differentiableAt

lemma familyContinuous (hf : TestFamily (n := n) T f) (ht : t ∈ T) : Continuous (f t) := by
  apply in_chart_continuous (n := n)
  intro c hreg x hx
  exact (sliceSmooth (liftSmooth hf ht c hreg hx)).continuousAt

def term (A : Forms n Y) (u : Y → ℝ) (f : ℝ → Y → ℝ) (t : ℝ) (y : Y) : ℝ :=
  deriv (fun s => f s y) t - gradientAction A u (f t) y

lemma termFormula (v : FirstVariation om u t) (hf : TestFamily (n := n) T f)
    (ht : t ∈ T) (c : Patch n Y) (hreg : SmoothPatch c)
    {x : RealCoord n} (hx : x ∈ realDom c) :
    term (om t) u f t (paramR c x) =
      fderiv ℝ (realLift f c) (t,x) (1,0) -
        fderiv ℝ (fun y => f t (paramR c y)) x (gradR (om t) u c x) := by
  have hd := (partialD ((liftSmooth hf ht c hreg hx).differentiableAt (by simp))).deriv
  have hc : HasFDerivAt (fun y => f t (paramR c y))
      ((fderiv ℝ (f t ∘ c.param) (realAxes n x)).comp (realAxes n).toContinuousLinearMap) x :=
    (spatialDiff hf ht c _ hx).hasFDerivAt.comp x (realAxes n).toContinuousLinearMap.hasFDerivAt
  have he : gradientAction (om t) u (f t) (paramR c x) =
      fderiv ℝ (fun y => f t (paramR c y)) x (gradR (om t) u c x) := by
    rw [hc.fderiv]
    change gradientAction (om t) u (f t) (c.param (realAxes n x)) =
      fderiv ℝ (f t ∘ c.param) (realAxes n x)
        (realAxes n ((realAxes n).symm (field (om t) u c (realAxes n x))))
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact action_in_chart v (spatialDiff hf ht) c hx
  exact congrArg₂ (fun a b : ℝ => a-b) hd he

lemma termContinuous (v : FirstVariation om u t) (hf : TestFamily (n := n) T f)
    (ht : t ∈ T) : Continuous (term (om t) u f t) := by
  apply in_chart_continuous (n := n)
  intro c hreg x hx
  have h := liftSmooth hf ht c hreg hx
  have h1 := sliceSmooth (dirSmooth h ((1 : ℝ),(0 : RealCoord n)))
  have h2 := (dSmooth (sliceSmooth h)).clm_apply (gradSmoothR v c hx)
  have hc := h1.sub h2
  have he : ContDiffAt ℝ ∞ (term (om t) u f t ∘ paramR c) x := by
    apply hc.congr_of_eventuallyEq
    filter_upwards [(domOpen c).mem_nhds hx] with y hy
    exact termFormula v hf ht c hreg hy
  exact he.continuousAt

lemma termZero (A : Forms n Y) (u : Y → ℝ) (f : ℝ → Y → ℝ) (t : ℝ)
    {S : Set Y} (hS : IsClosed S) (hz : ∀ s y, y ∉ S → f s y = 0)
    {y : Y} (hy : y ∉ S) : term A u f t y = 0 := by
  let c := selectedChart n y
  let z := reader c y
  have hc : y ∈ chartSet c := selected_mem _
  have hread := readSpec c hc
  have hnear : Sᶜ ∈ 𝓝 (c.param z) := by
    change Sᶜ ∈ 𝓝 (c.param (reader c y))
    rw [hread.2.1]
    exact hS.isOpen_compl.mem_nhds hy
  have he : (f t ∘ c.param) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [(c.hol z hread.1).continuousAt.tendsto hnear] with w hw
    exact hz t _ hw
  have hf : (fun s => f s y) = (fun _ : ℝ => (0 : ℝ)) := funext (fun s => hz s y hy)
  change deriv (fun s => f s y) t - fderiv ℝ (f t ∘ c.param) z (field A u c z) = 0
  rw [hf,zeroFD he]
  simp

lemma termSub (v : FirstVariation om u t) (hf : TestFamily (n := n) T f)
    (hg : TestFamily (n := n) T g) (ht : t ∈ T) (y : Y) :
    term (om t) u (fun s z => f s z - g s z) t y =
      term (om t) u f t y - term (om t) u g t y := by
  obtain ⟨c,hreg,hy⟩ := smoothPatchCover (n := n) y
  let x := invR c y
  have hx : x ∈ realDom c := inv_mem c hy
  have h1 := liftSmooth hf ht c hreg hx
  have h2 := liftSmooth hg ht c hreg hx
  have htime := dirSub (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp))
    ((1 : ℝ),(0 : RealCoord n))
  have hspace := dirSub ((sliceSmooth h1).differentiableAt (by simp))
    ((sliceSmooth h2).differentiableAt (by simp)) (gradR (om t) u c x)
  have he : term (om t) u (fun s z => f s z - g s z) t (paramR c x) =
      term (om t) u f t (paramR c x) - term (om t) u g t (paramR c x) := by
    rw [termFormula v (familySub hf hg) ht c hreg hx,
      termFormula v hf ht c hreg hx,termFormula v hg ht c hreg hx]
    change fderiv ℝ (fun p => realLift f c p - realLift g c p) (t,x) (1,0) -
      fderiv ℝ (fun z => realLift f c (t,z) - realLift g c (t,z)) x (gradR (om t) u c x) =
      (fderiv ℝ (realLift f c) (t,x) (1,0) -
        fderiv ℝ (fun z => realLift f c (t,z)) x (gradR (om t) u c x)) -
      (fderiv ℝ (realLift g c) (t,x) (1,0) -
        fderiv ℝ (fun z => realLift g c (t,z)) x (gradR (om t) u c x))
    rw [htime,hspace]
    ring
  simpa only [x,param_inv c hy] using he

variable [T2Space Y]

/-- The transport formula for a family supported in a compact part of one
    chart. The integral of div(fρW) is zero by coordinate translations. -/
theorem localIntegralTransport (v : FirstVariation om u t) (ht : T ∈ 𝓝 t)
    (hk : ∀ s ∈ T, Kahler (om s)) (hr : SmoothDensities T om)
    (hf : TestFamily (n := n) T f) (c : Patch n Y) (hreg : SmoothPatch c)
    {K : Set (RealCoord n)} (hK : IsCompact K) (hsub : K ⊆ realDom c)
    (hz : ∀ s y, y ∉ paramR c '' K → f s y = 0) :
    HasDerivAt (fun s => ∫ y, f s y ∂dV (om s))
      (∫ y, term (om t) u f t y ∂dV (om t)) t := by
  have ht' : t ∈ T := mem_of_mem_nhds ht
  let G := fun p : ℝ × RealCoord n => realLift f c p * rho (om p.1) c p.2
  let H := fun x => G (t,x)
  let W := gradR (om t) u c
  let R := rho (om t) c
  let Z := fun x => H x • W x
  let F := term (om t) u f t
  let Q := fun x => F (paramR c x) * R x
  let D := fun x => fderiv ℝ G (t,x) (1,0)
  have hG (s) (hs : s ∈ T) (x) (hx : x ∈ realDom c) : ContDiffAt ℝ ∞ G (s,x) :=
    (liftSmooth hf hs c hreg hx).mul (hr s hs c x hx)
  have hH (x) (hx : x ∈ realDom c) : ContDiffAt ℝ ∞ H x := sliceSmooth (hG t ht' x hx)
  have hW (x) (hx : x ∈ realDom c) : ContDiffAt ℝ ∞ W x := gradSmoothR v c hx
  have hZ (x) (hx : x ∈ realDom c) : ContDiffAt ℝ ∞ Z x := (hH x hx).smul (hW x hx)
  have hzZ (x) (hx : x ∈ realDom c) (hn : x ∉ K) : Z x = 0 := by
    have hnot : paramR c x ∉ paramR c '' K := by
      rintro ⟨z,hz',he⟩
      exact hn (param_inj c (hsub hz') hx he ▸ hz')
    change (f t (paramR c x) * R x) • W x = 0
    rw [hz t _ hnot,zero_mul,zero_smul]
  have hdiv := integral_divergence (domOpen c) hK hsub Z hZ hzZ
  have hFC : Continuous F := termContinuous v hf ht'
  have hFZ (y) (hy : y ∉ paramR c '' K) : F y = 0 :=
    termZero _ _ _ _ (compact_image c hK hsub).isClosed hz hy
  have hDC : ContinuousOn D K := by
    intro x hx
    exact (sliceSmooth (dirSmooth (hG t ht' x (hsub hx))
      ((1 : ℝ),(0 : RealCoord n)))).continuousAt.continuousWithinAt
  have hQC : ContinuousOn Q K := by
    intro x hx
    have hc : ContinuousAt (F ∘ paramR c) x := hFC.continuousAt.comp (param_cont c (hsub hx))
    exact (hc.mul (rhoSmooth v.kahler c (hsub hx)).continuousAt).continuousWithinAt
  have hpoint (x) (hx : x ∈ K) : D x - Q x = divR Z x := by
    have hx' := hsub hx
    have hf' := liftSmooth hf ht' c hreg hx'
    have h1 : D x = fderiv ℝ (realLift f c) (t,x) (1,0) * R x +
        f t (paramR c x) * (fderiv ℝ R x (W x) + divR W x * R x) :=
      (partialD ((hG t ht' x hx').differentiableAt (by simp))).unique
        ((partialD (hf'.differentiableAt (by simp))).mul (densityRate v c hx'))
    have h2 : divR Z x = fderiv ℝ H x (W x) + H x * divR W x :=
      divMul ((hH x hx').differentiableAt (by simp)) ((hW x hx').differentiableAt (by simp))
    have h3 : fderiv ℝ H x (W x) =
        fderiv ℝ (fun y => f t (paramR c y)) x (W x) * R x +
        f t (paramR c x) * fderiv ℝ R x (W x) :=
      dirMul ((sliceSmooth hf').differentiableAt (by simp))
        ((rhoSmooth v.kahler c hx').differentiableAt (by simp)) (W x)
    have h4 : Q x = (fderiv ℝ (realLift f c) (t,x) (1,0) -
        fderiv ℝ (fun y => f t (paramR c y)) x (W x)) * R x :=
      congrArg (fun a : ℝ => a * R x) (termFormula v hf ht' c hreg hx')
    have h5 : H x = f t (paramR c x) * R x := rfl
    rw [h1,h2,h3,h4,h5]
    ring
  have he : (∫ x in K, D x) = ∫ x in K, Q x := by
    apply sub_eq_zero.mp
    rw [← integral_sub (hDC.integrableOn_compact hK) (hQC.integrableOn_compact hK)]
    refine Eq.trans ?_ hdiv
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hpoint x hx
  have hd : HasDerivAt (fun s => ∫ x in K, G (s,x)) (∫ x in K, D x) t :=
    compactTimeD ht hK G (fun s hs x hx => hG s hs x (hsub hx))
  rw [he] at hd
  rw [integral_in_patch v.kahler c hK hsub hFC hFZ]
  apply hd.congr_of_eventuallyEq
  filter_upwards [ht] with s hs
  exact integral_in_patch (hk s hs) c hK hsub (familyContinuous hf hs) (hz s)

end ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
end
