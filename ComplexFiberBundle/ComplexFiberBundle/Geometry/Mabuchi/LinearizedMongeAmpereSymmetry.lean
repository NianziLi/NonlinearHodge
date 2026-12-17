import ComplexFiberBundle.Geometry.Mabuchi.KahlerIntegralTransport
import ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeOrientation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ContDiff Manifold Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeOrientation

namespace ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

/- Li–Sheng, §5, Proposition 5.27.  We work at the single Kähler form
   where linearization is sought.  Its infinitesimal variation is valid
   for every smooth real direction, with no condition on the mean. -/

section Real
variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma diffDerivative {f : E → F} {x : E} (h : ContDiffAt ℝ ∞ f x) :
    DifferentiableAt ℝ (fderiv ℝ f) x :=
  let h₁ : ContDiffAt ℝ 1 (fderiv ℝ f) x := h.fderiv_right (by simp)
  h₁.differentiableAt (by simp)

private lemma nearbyDifferentiable {f : E → F} {x : E}
    (h : ContDiffAt ℝ ∞ f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  have h1 : ContDiffAt ℝ 1 f x := h.of_le (by simp)
  exact (h1.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp)

private lemma secondChain (f : F → X) (u : E → F) (x : E)
    (hf : ContDiffAt ℝ ∞ f (u x)) (hu : ContDiffAt ℝ ∞ u x) (a b : E) :
    fderiv ℝ (fderiv ℝ (f ∘ u)) x a b =
      fderiv ℝ f (u x) (fderiv ℝ (fderiv ℝ u) x a b) +
      fderiv ℝ (fderiv ℝ f) (u x) (fderiv ℝ u x a) (fderiv ℝ u x b) := by
  have du := hu.differentiableAt (by simp)
  have germ : (fun y => fderiv ℝ (f ∘ u) y b) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f (u y) (fderiv ℝ u y b) := by
    filter_upwards [nearbyDifferentiable hu,
      du.continuousAt.tendsto.eventually (nearbyDifferentiable hf)] with y hy hz
    exact congrArg (fun L : E →L[ℝ] X => L b)
      (hz.hasFDerivAt.comp y hy.hasFDerivAt).fderiv
  let B : (E →L[ℝ] X) →L[ℝ] X := ContinuousLinearMap.apply ℝ X b
  let D : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F b
  have hl := B.hasFDerivAt.comp x (diffDerivative (hf.comp x hu)).hasFDerivAt
  have hr := ((diffDerivative hf).hasFDerivAt.comp x du.hasFDerivAt).clm_apply
    (D.hasFDerivAt.comp x (diffDerivative hu).hasFDerivAt)
  have he := hl.fderiv.symm.trans (germ.fderiv_eq.trans hr.fderiv)
  have h := congrArg (fun L : E →L[ℝ] X => L a) he
  first | exact h | exact h.trans (add_comm _ _)


end Real

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [T2Space Y] [CompactSpace Y] [BorelSpace Y]
  [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

/-- The genuine real ddᶜ, with dᶜu = −du ∘ J. -/
def delta (f : Coord n → ℝ) (z : Coord n) : Bilinear n :=
  let M := metricOf n (fderiv ℝ (fderiv ℝ f) z)
  M.flip - M

lemma delta_apply (f : Coord n → ℝ) (z a b : Coord n) :
    delta f z a b = fderiv ℝ (fderiv ℝ f) z b (Complex.I • a) -
      fderiv ℝ (fderiv ℝ f) z a (Complex.I • b) := rfl

private lemma complexLinearDerivative {T : Coord n → Coord n} {z : Coord n}
    (h : DifferentiableAt ℂ T z) (v : Coord n) :
    fderiv ℝ T z (Complex.I • v) = Complex.I • fderiv ℝ T z v := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact (fderiv ℂ T z).map_smul Complex.I v

private lemma deltaComposition {T : Coord n → Coord n} {f : Coord n → ℝ} {z : Coord n}
    (hT : ContDiffAt ℝ ∞ T z) (hhol : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ T w)
    (hf : ContDiffAt ℝ ∞ f (T z)) (a b : Coord n) :
    delta (f ∘ T) z a b = delta f (T z) (fderiv ℝ T z a) (fderiv ℝ T z b) := by
  let H := fderiv ℝ (fderiv ℝ T) z
  let J : Coord n →L[ℝ] Coord n := Complex.I • ContinuousLinearMap.id ℝ (Coord n)
  have hd (v : Coord n) : HasFDerivAt (fun w => fderiv ℝ T w v)
      ((ContinuousLinearMap.apply ℝ (Coord n) v).comp H) z :=
    (ContinuousLinearMap.apply ℝ (Coord n) v).hasFDerivAt.comp z
      (diffDerivative hT).hasFDerivAt
  have h₂ (u v : Coord n) : H u (Complex.I • v) = Complex.I • H u v := by
    have he : (fun w => fderiv ℝ T w (Complex.I • v)) =ᶠ[𝓝 z]
        J ∘ (fun w => fderiv ℝ T w v) :=
      hhol.mono fun _ hw => complexLinearDerivative hw v
    have h := (hd (Complex.I • v)).fderiv.symm.trans
      (he.fderiv_eq.trans (J.hasFDerivAt.comp z (hd v)).fderiv)
    exact congrArg (fun L : Coord n →L[ℝ] Coord n => L u) h
  have hs (u v : Coord n) : H u v = H v u := hT.isSymmSndFDerivAt (by simp) u v
  have hi := complexLinearDerivative hhol.self_of_nhds
  have hchain (u v : Coord n) : fderiv ℝ (fderiv ℝ (f ∘ T)) z u v =
      fderiv ℝ f (T z) (H u v) +
      fderiv ℝ (fderiv ℝ f) (T z) (fderiv ℝ T z u) (fderiv ℝ T z v) :=
    secondChain f T z hf hT u v
  unfold delta
  change fderiv ℝ (fderiv ℝ (f ∘ T)) z b (Complex.I • a) -
    fderiv ℝ (fderiv ℝ (f ∘ T)) z a (Complex.I • b) = _
  rw [hchain,hchain,hi,hi,h₂,h₂,hs b a]
  change _ = fderiv ℝ (fderiv ℝ f) (T z) (fderiv ℝ T z b) (Complex.I • fderiv ℝ T z a) -
    fderiv ℝ (fderiv ℝ f) (T z) (fderiv ℝ T z a) (Complex.I • fderiv ℝ T z b)
  ring

private lemma changeSmooth (c d : Patch n Y) (hsc : SmoothPatch c) (hsd : SmoothPatch d)
    {z : Coord n} (hz : z ∈ c.dom) (hy : c.param z ∈ chartSet d) :
    ContDiffAt ℝ ∞ (changeParam c d) z := by
  have ha : ContMDiffAt 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ∞ (changeParam c d) z :=
    (hsd.2.contMDiffAt (d.openImage.mem_nhds hy)).comp z
      (hsc.1.contMDiffAt (c.openDom.mem_nhds hz))
  have hc : ContDiffAt ℂ ∞ (changeParam c d) z := contMDiffAt_iff_contDiffAt.mp ha
  first
  | exact hc.restrict_scalars ℝ
  | exact hc.restrictScalars ℝ


/-- Affine perturbation by ddᶜf on the chart domains. -/
def perturb (A : Forms n Y) (f : Y → ℝ) (s : ℝ) : Forms n Y :=
  fun c z => A c z + s • delta (f ∘ c.param) z

lemma perturb_zero (A : Forms n Y) (f : Y → ℝ) : perturb A f 0 = A := by
  funext c z
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  change A c z a b + (0 : ℝ) * delta (f ∘ c.param) z a b = A c z a b
  rw [zero_mul,add_zero]

private lemma base_pos {B : Forms n Y} (hB : Kahler B) (c : Patch n Y)
    {z : Coord n} (hz : z ∈ c.dom) : 0 < volumeCoefficient (B c z) := by
  have h := (hB.1 c).2.2 z hz
  exact positiveVolumeCoefficient _ h.1 h.2.1 h.2.2.1

private lemma perturb_change {A : Forms n Y} {f : Y → ℝ}
    (hA : Kahler A) (hf : SmoothPotential (n := n) f) (s : ℝ)
    (c d : Patch n Y) (hc : SmoothPatch c) (hd : SmoothPatch d)
    {z : Coord n} (hz : z ∈ c.dom) (hy : c.param z ∈ chartSet d) :
    perturb A f s c z = frameForm (perturb A f s d (changeParam c d z))
      (fderiv ℝ (changeParam c d) z) := by
  let g := changeParam c d
  obtain ⟨hg,hg',he⟩ := transition_data c d hz hy
  have hh : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w := by
    filter_upwards [c.openDom.mem_nhds hz,
      (c.hol z hz).continuousAt.tendsto (d.openImage.mem_nhds hy)] with w hw hw'
    exact (transition_data c d hw hw').2.1
  have hfg : f ∘ c.param =ᶠ[𝓝 z] (f ∘ d.param) ∘ g :=
    he.mono (fun w hw => congrArg f hw)
  have hδ : delta (f ∘ c.param) z = delta ((f ∘ d.param) ∘ g) z := by
    unfold delta
    rw [hfg.fderiv.fderiv_eq]
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  let P := fderiv ℝ g z
  change A c z a b + s * delta (f ∘ c.param) z a b =
    A d (g z) (P a) (P b) + s * delta (f ∘ d.param) (g z) (P a) (P b)
  rw [hA.2 c d z g hz hg hg' he a b,hδ]
  exact congrArg (fun x : ℝ => A d (g z) (P a) (P b) + s * x)
    (deltaComposition (changeSmooth c d hc hd hz hy) hh
      ((hf.2 d).contDiffAt (d.openDom.mem_nhds hg)) a b)

private def patchAt (y : Y) : Patch n Y :=
  Classical.choose (smoothPatchCover (n := n) y)

/-- The volume ratio of ω_A + s ddᶜf against the fixed reference B. -/
def ratio (B A : Forms n Y) (f : Y → ℝ) (s : ℝ) (y : Y) : ℝ :=
  let c := patchAt (n := n) y
  let z := reader c y
  volumeCoefficient (perturb A f s c z) / volumeCoefficient (B c z)

theorem ratio_in_chart {B A : Forms n Y} {f : Y → ℝ}
    (hB : Kahler B) (hA : Kahler A) (hf : SmoothPotential (n := n) f)
    (c : Patch n Y) (hc : SmoothPatch c) {z : Coord n} (hz : z ∈ c.dom) (s : ℝ) :
    ratio B A f s (c.param z) =
      volumeCoefficient (perturb A f s c z) / volumeCoefficient (B c z) := by
  let d := patchAt (n := n) (c.param z)
  have hd : SmoothPatch d ∧ c.param z ∈ chartSet d :=
    Classical.choose_spec (smoothPatchCover (n := n) (c.param z))
  let g := changeParam c d
  let P := fderiv ℝ g z
  obtain ⟨hg, hg', he⟩ := transition_data c d hz hd.2
  have hb : B c z = frameForm (B d (g z)) P := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact hB.2 c d z g hz hg hg' he a b
  have ha : perturb A f s c z = frameForm (perturb A f s d (g z)) P :=
    perturb_change hA hf s c d hc hd.1 hz hd.2
  change volumeCoefficient (perturb A f s d (g z)) / volumeCoefficient (B d (g z)) = _
  apply (div_eq_div_iff (base_pos hB d hg).ne' (base_pos hB c hz).ne').mpr
  rw [ha,hb,volumeInFrame,volumeInFrame]
  ring


private lemma variation {A : Forms n Y} {f : Y → ℝ}
    (hA : Kahler A) (hf : SmoothPotential (n := n) f) :
    FirstVariation (perturb A f) f 0 ∧
    ∀ (c : Patch n Y) z, z ∈ c.dom →
      (∀ a b : Coord n, metricOf n (A c z) a b = metricOf n (A c z) b a) ∧
      metricOf n (A c z) (field A f c z) = fderiv ℝ (f ∘ c.param) z := by
  have hk (s : ℝ) (hs : s ∈ ({0} : Set ℝ)) : Kahler (perturb A f s) := by
    change s = 0 at hs
    rwa [hs,perturb_zero]
  have hv (s : ℝ) (_ : s ∈ ({0} : Set ℝ)) (c : Patch n Y) (z : Coord n)
      (_ : z ∈ c.dom) (a b : Coord n) :
      HasDerivAt (fun r => perturb A f r c z a b) (2 * ddc f c z a b) s := by
    have he : 2 * ddc f c z a b = delta (f ∘ c.param) z a b := by
      rw [delta_apply]
      unfold ddc
      ring
    rw [he]
    have hl := (hasDerivAt_const s (A c z a b)).add
      ((hasDerivAt_id s).mul_const (delta (f ∘ c.param) z a b))
    rw [one_mul,zero_add] at hl
    exact hl
  have h := (variationOnOpenCharts ({0} : Set ℝ) (perturb A f) (fun _ => f)
    (fun s hs c => ((localKahler_iff_zeroExtended c.dom _).mp ((hk s hs).1 c)).2)
    (fun s hs => (hk s hs).2) (fun _ _ => hf.2) hv).2.2 0 rfl
  refine ⟨⟨hk 0 rfl,hf,?_,?_⟩,?_⟩
  · intro c z hz
    exact (h c z hz).2.2.1
  · intro c z hz
    exact (h c z hz).2.2.2.2.1
  · intro c z hz
    rw [← perturb_zero A f]
    exact ⟨(h c z hz).1,(h c z hz).2.1⟩

/-- Directional derivative at A of the volume ratio relative to B. -/
def linearize (B A : Forms n Y) (f : Y → ℝ) (y : Y) : ℝ :=
  deriv (fun s => ratio B A f s y) 0

variable {B A : Forms n Y} {f v : Y → ℝ}

lemma ratio_deriv (hB : Kahler B) (hA : Kahler A) (hf : SmoothPotential (n := n) f)
    (y : Y) : HasDerivAt (fun s => ratio B A f s y) (linearize B A f y) 0 := by
  let c := patchAt (n := n) y
  let z := reader c y
  have hy : y ∈ chartSet c := (Classical.choose_spec (smoothPatchCover (n := n) y)).2
  have h := ((variation hA hf).1.volumeRate c z (readSpec c hy).1).div_const (volumeCoefficient (B c z))
  exact h.differentiableAt.hasDerivAt

private def Rate (B : Forms n Y) (om : ℝ → Forms n Y) (f L : Y → ℝ) : Prop :=
  ∀ (c : Patch n Y), SmoothPatch c → ∀ x ∈ realDom c,
    L (paramR c x) * rho B c x =
      fderiv ℝ (rho (om 0) c) x (gradR (om 0) f c x) +
        divR (gradR (om 0) f c) x * rho (om 0) c x

private lemma rate (hB : Kahler B) (hA : Kahler A) (hf : SmoothPotential (n := n) f) :
    Rate B (perturb A f) f (linearize B A f) := by
  intro c hc x hx
  let z := realAxes n x
  have h := (ratio_deriv hB hA hf (paramR c x)).mul_const (rho B c x)
  refine (h.congr_of_eventuallyEq ?_).unique (densityRate (variation hA hf).1 c hx)
  apply Eventually.of_forall
  intro s
  change densityScale n * volumeCoefficient (perturb A f s c z) =
    ratio B A f s (c.param z) * (densityScale n * volumeCoefficient (B c z))
  rw [ratio_in_chart hB hA hf c hc hx]
  rw [mul_comm (densityScale n) (volumeCoefficient (B c z)),← mul_assoc,
    div_mul_cancel₀ _ (base_pos hB c hx).ne', mul_comm]

variable {om : ℝ → Forms n Y} {L : Y → ℝ}

private lemma rate_cont (hB : Kahler B) (h : FirstVariation om f 0)
    (hl : Rate B om f L) : Continuous L := by
  apply in_chart_continuous (n := n)
  intro c hc x hx
  let W := gradR (om 0) f c
  let R := rho (om 0) c
  have hw : ContDiffAt ℝ ∞ W x := gradSmoothR h c hx
  have hr : ContDiffAt ℝ ∞ R x := rhoSmooth h.kahler c hx
  have hd : ContinuousAt (divR W) x := by
    unfold divR
    let D := fun i : AxisIndex n => fun y => fderiv ℝ (fun w => W w i) y (basisRay i)
    refine (smoothSum Finset.univ D ?_).continuousAt
    intro i
    exact dirSmooth ((clmAt (projectionR i) _).comp x hw) (basisRay i)
  have hp (y) (hy : y ∈ realDom c) : rho B c y ≠ 0 := by
    unfold rho
    rw [density_eq_max (good_in_chart hB c hy), max_eq_left (base_pos hB c hy).le]
    exact (base_pos hB c hy).ne'
  have hdR := ((dSmooth hr).clm_apply hw).continuousAt
  apply ((hdR.add (hd.mul hr.continuousAt)).div
    (rhoSmooth hB c hx).continuousAt (hp x hx)).congr_of_eventuallyEq
  filter_upwards [(domOpen c).mem_nhds hx] with y hy
  exact (eq_div_iff (hp y hy)).mpr (hl c hc y hy)


/-- Integration by parts on a compact subset of one regular patch. -/
private lemma localGreen {u : Y → ℝ} (hB : Kahler B) (v : FirstVariation om u 0)
    (hl : Rate B om u L) (hL : Continuous L) {f : ℝ → Y → ℝ}
    (hf : TestFamily (n := n) {0} f) (htime : ∀ s, f s = f 0)
    (c : Patch n Y) (hreg : SmoothPatch c)
    {K : Set (RealCoord n)} (hK : IsCompact K) (hsub : K ⊆ realDom c)
    (hz : ∀ s y, y ∉ paramR c '' K → f s y = 0) :
    (∫ y, f 0 y * L y ∂dV B) = ∫ y, term (om 0) u f 0 y ∂dV (om 0) := by
  let t : ℝ := 0
  have ht' : t ∈ ({0} : Set ℝ) := rfl
  let R := rho (om t) c
  let H := fun x => f t (paramR c x) * R x
  let W := gradR (om t) u c
  let Z := fun x => H x • W x
  let F := term (om t) u f t
  let Q := fun x => F (paramR c x) * R x
  let G := fun y => f t y * L y
  let D := fun x => G (paramR c x) * rho B c x
  have hH (x) (hx : x ∈ realDom c) : ContDiffAt ℝ ∞ H x :=
    (sliceSmooth (liftSmooth hf ht' c hreg hx)).mul (rhoSmooth v.kahler c hx)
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
  have hGC : Continuous G := (familyContinuous hf ht').mul hL
  have hGZ (y) (hy : y ∉ paramR c '' K) : G y = 0 := by
    change f t y * L y = 0
    rw [hz t y hy,zero_mul]
  have hDC : ContinuousOn D K := by
    intro x hx
    have hc : ContinuousAt (G ∘ paramR c) x := hGC.continuousAt.comp (param_cont c (hsub hx))
    exact (hc.mul (rhoSmooth hB c (hsub hx)).continuousAt).continuousWithinAt
  have hQC : ContinuousOn Q K := by
    intro x hx
    have hc : ContinuousAt (F ∘ paramR c) x := hFC.continuousAt.comp (param_cont c (hsub hx))
    exact (hc.mul (rhoSmooth v.kahler c (hsub hx)).continuousAt).continuousWithinAt
  have hpoint (x) (hx : x ∈ K) : D x - Q x = divR Z x := by
    have hx' := hsub hx
    have hf' := liftSmooth hf ht' c hreg hx'
    have h1 : D x = fderiv ℝ (realLift f c) (t,x) (1,0) * R x +
        f t (paramR c x) * (fderiv ℝ R x (W x) + divR W x * R x) := by
      have hc : (fun s => realLift f c (s,x)) = (fun _ : ℝ => f 0 (paramR c x)) := by
        funext s
        exact congrFun (htime s) _
      have h0 := (partialD (hf'.differentiableAt (by simp))).deriv
      rw [hc,deriv_const] at h0
      rw [← h0,zero_mul,zero_add]
      change f t (paramR c x) * L (paramR c x) * rho B c x = _
      rw [mul_assoc,hl c hreg x hx']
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
  rw [integral_in_patch hB c hK hsub hGC hGZ,
    integral_in_patch v.kahler c hK hsub hFC hFZ]
  exact he

private structure Cutoff (p : Y) where
  chart : Patch n Y
  regular : SmoothPatch chart
  K : Set (RealCoord n)
  compact : IsCompact K
  inside : K ⊆ realDom chart
  weight : Y → ℝ
  supported : ∀ y ∉ paramR chart '' K, weight y = 0
  smooth : ∀ (d : Patch n Y), SmoothPatch d → ∀ z ∈ d.dom,
    ContDiffAt ℝ ∞ (weight ∘ d.param) z
  one : ∀ᶠ y in 𝓝 p, weight y = 1

private lemma cutoff_exists (p : Y) : Nonempty (Cutoff (n := n) p) := by
  classical
  obtain ⟨c,hreg,hp⟩ := smoothPatchCover (n := n) p
  let x := invR c p
  obtain ⟨r,hr,hsub⟩ := smallBall c (inv_mem c hp)
  let K := closedBall x r
  have hk : IsCompact K := isCompact_closedBall _ _
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let w := fun y => if y ∈ chartSet c then b (invR c y) else 0
  have hw (y) (hy : y ∉ paramR c '' K) : w y = 0 := by
    by_cases hm : y ∈ chartSet c
    · change (if y ∈ chartSet c then b (invR c y) else 0) = 0
      rw [if_pos hm]
      have hn : invR c y ∉ K := fun h => hy ⟨_,h,param_inv c hm⟩
      have hdist : r < dist (invR c y) x := lt_of_not_ge (fun h => hn (mem_closedBall.mpr h))
      exact b.zero_of_le_dist hdist.le
    · exact if_neg hm
  refine ⟨⟨c,hreg,K,hk,hsub,w,hw,?_,?_⟩⟩
  · intro d hd z hz
    by_cases hmem : d.param z ∈ chartSet c
    · have ht := changeSmooth d c hd hreg hz hmem
      have hcoord : ContDiffAt ℝ ∞ (fun a => invR c (d.param a)) z :=
        (clmAt (realAxes n).symm.toContinuousLinearMap _).comp z ht
      have hb : ContDiff ℝ ∞ (b : RealCoord n → ℝ) := b.contDiff
      have hg : ContDiffAt ℝ ∞ (fun a => b (invR c (d.param a))) z :=
        hb.contDiffAt.comp z hcoord
      apply hg.congr_of_eventuallyEq
      filter_upwards [(d.hol z hz).continuousAt.tendsto (c.openImage.mem_nhds hmem)] with a ha
      exact if_pos ha
    · have hn : d.param z ∉ paramR c '' K := by
        rintro ⟨a,ha,he⟩
        exact hmem (he ▸ param_mem c (hsub ha))
      have ho := (compact_image c hk hsub).isClosed.isOpen_compl
      have h0 : ContDiffAt ℝ ∞ (fun _ : Coord n => (0 : ℝ)) z := contDiffAt_const
      apply h0.congr_of_eventuallyEq
      filter_upwards [(d.hol z hz).continuousAt.tendsto (ho.mem_nhds hn)] with a ha
      exact hw _ ha
  · have hball : closedBall x b.rIn ∈ 𝓝 (invR c p) := closedBall_mem_nhds _ b.rIn_pos
    filter_upwards [c.openImage.mem_nhds hp,(inv_cont c hp).tendsto hball] with y hy hb
    change (if y ∈ chartSet c then b (invR c y) else 0) = 1
    have hy' : y ∈ chartSet c := hy
    have hb' : invR c y ∈ closedBall x b.rIn := hb
    rw [if_pos hy']
    exact b.one_of_mem_closedBall hb'

private lemma cutFamily {T : Set ℝ} {f : ℝ → Y → ℝ} (hf : TestFamily (n := n) T f)
    {p : Y} (b : Cutoff (n := n) p) :
    TestFamily (n := n) T (fun s y => b.weight y * f s y) := by
  intro s hs c hreg z hz
  have hsnd : ContDiffAt ℝ ∞ (fun q : ℝ × Coord n => q.2) (s,z) := contDiffAt_snd
  have hw := (b.smooth c hreg z hz).comp (s,z) hsnd
  have hmul := hw.mul (hf s hs c hreg z hz)
  exact hmul


private lemma finiteGreen {u : Y → ℝ} (hB : Kahler B) (v : FirstVariation om u 0)
    (hl : Rate B om u L) (hL : Continuous L)
    (b : ∀ p : Y, Cutoff (n := n) p) (I : Finset Y) (f : ℝ → Y → ℝ)
    (hf : TestFamily (n := n) {0} f) (htime : ∀ s, f s = f 0)
    (hz : ∀ y, (∀ i ∈ I, (b i).weight y ≠ 1) → ∀ s, f s y = 0) :
    (∫ y, f 0 y * L y ∂dV B) = ∫ y, term (om 0) u f 0 y ∂dV (om 0) := by
  classical
  let t : ℝ := 0
  have ht' : t ∈ ({0} : Set ℝ) := rfl
  induction I using Finset.induction_on generalizing f with
  | empty =>
    have hf0 : f = (fun _ _ => (0 : ℝ)) := by
      funext s y
      exact hz y (by simp) s
    subst f
    have hzero : term (om t) u (fun _ _ => 0) t = (fun _ => (0 : ℝ)) := by
      funext y
      exact termZero _ _ _ _ isClosed_empty (fun _ _ _ => rfl) (Set.notMem_empty y)
    unfold t at hzero
    rw [hzero]
    simp
  | @insert i I hi ih =>
    let g := fun s y => (b i).weight y * f s y
    let q := fun s y => f s y - g s y
    have hg : TestFamily (n := n) {0} g := cutFamily hf (b i)
    have hq : TestFamily (n := n) {0} q := familySub hf hg
    have hgs (s) (y) (hy : y ∉ paramR (b i).chart '' (b i).K) : g s y = 0 := by
      change (b i).weight y * f s y = 0
      rw [(b i).supported y hy,zero_mul]
    have hqs (y) (hy : ∀ j ∈ I, (b j).weight y ≠ 1) (s) : q s y = 0 := by
      change f s y - (b i).weight y * f s y = 0
      by_cases hiy : (b i).weight y = 1
      · rw [hiy,one_mul,sub_self]
      · have h0 := hz y (by
          intro j hj
          rcases Finset.mem_insert.mp hj with he | hm
          · subst j
            exact hiy
          · exact hy j hm) s
        rw [h0,mul_zero,sub_self]
    have hgt (s) : g s = g 0 := by simp only [g,htime s]
    have hqt (s) : q s = q 0 := by simp only [q,htime s,hgt s]
    have hdg := localGreen hB v hl hL hg hgt (b i).chart (b i).regular
      (b i).compact (b i).inside hgs
    have hdq := ih q hq hqt hqs
    have hsum : (∫ y, term (om t) u f t y ∂dV (om t)) =
        (∫ y, term (om t) u g t y ∂dV (om t)) + (∫ y, term (om t) u q t y ∂dV (om t)) := by
      rw [← integral_add (continuous_integrable v.kahler (termContinuous v hg ht'))
        (continuous_integrable v.kahler (termContinuous v hq ht'))]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        have he : term (om t) u q t y = term (om t) u f t y - term (om t) u g t y :=
          termSub v hf hg ht' y
        change term (om t) u f t y = term (om t) u g t y + term (om t) u q t y
        rw [he]
        ring
    rw [hsum,← hdg,← hdq]
    have ig : Integrable (fun y => g 0 y * L y) (dV B) :=
      continuous_integrable hB ((familyContinuous hg ht').mul hL)
    have iq : Integrable (fun y => q 0 y * L y) (dV B) :=
      continuous_integrable hB ((familyContinuous hq ht').mul hL)
    rw [← integral_add ig iq]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      change f t y * L y = g t y * L y + (f t y - g t y) * L y
      ring

theorem green (hB : Kahler B) (hA : Kahler A) (hf : SmoothPotential (n := n) f)
    (hv : SmoothPotential (n := n) v) :
    (∫ y, v y * linearize B A f y ∂dV B) =
      ∫ y, -gradientAction A f v y ∂dV A := by
  classical
  let p : ℝ → Y → ℝ := fun _ => v
  have hp : TestFamily (n := n) {0} p := by
    intro s hs c hc z hz
    have h := (hv.2 c).contDiffAt (c.openDom.mem_nhds hz)
    have hsnd : ContDiffAt ℝ ∞ (fun w : ℝ × Coord n => w.2) (s,z) := contDiffAt_snd
    have hcomp := h.comp (s,z) hsnd
    exact hcomp
  let b : ∀ x : Y, Cutoff (n := n) x := fun x => Classical.choice (cutoff_exists (n := n) x)
  let U := fun x : Y => interior {y : Y | (b x).weight y = 1}
  have hU (x : Y) : x ∈ U x := mem_interior_iff_mem_nhds.mpr (b x).one
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover U (fun _ => isOpen_interior)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hU x⟩)
  have hvar := (variation hA hf).1
  have hl := rate hB hA hf
  have hh := finiteGreen hB hvar hl (rate_cont hB hvar hl) b I p hp (fun _ => rfl) (by
    intro y hy
    obtain ⟨i,hiy⟩ := Set.mem_iUnion.mp (hI (Set.mem_univ y))
    obtain ⟨hi,hmem⟩ := Set.mem_iUnion.mp hiy
    exact (hy i hi (interior_subset hmem)).elim)
  rw [perturb_zero] at hh
  refine hh.trans ?_
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change deriv (fun _ : ℝ => v y) 0 - gradientAction A f v y = _
    rw [deriv_const,zero_sub]


theorem green_symmetry (hB : Kahler B) (hA : Kahler A) (hf : SmoothPotential (n := n) f)
    (hv : SmoothPotential (n := n) v) :
    (∫ y, v y * linearize B A f y ∂dV B) =
      ∫ y, f y * linearize B A v y ∂dV B := by
  rw [green hB hA hf hv,green hB hA hv hf]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  let c := selectedChart n y
  let z := reader c y
  have hy : y ∈ chartSet c := selected_mem _
  have hz : z ∈ c.dom := (readSpec c hy).1
  have hp := (variation hA hf).2 c z hz
  have hq := (variation hA hv).2 c z hz
  let X := field A f c z
  let Z := field A v c z
  change -fderiv ℝ (v ∘ c.param) z X = -fderiv ℝ (f ∘ c.param) z Z
  exact congrArg Neg.neg ((DFunLike.congr_fun hq.2 X).symm.trans
    ((hp.1 Z X).trans (DFunLike.congr_fun hp.2 Z)))

private def jet (u : Coord n → ℝ) (z : Coord n) : Bilinear n := fderiv ℝ (fderiv ℝ u) z

private lemma jet_add_line {u v : Coord n → ℝ} {z : Coord n}
    (hu : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ u x)
    (hv : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ v x) (t : ℝ) :
    jet (fun x => u x + t * v x) z = jet u z + t • jet v z := by
  have he : fderiv ℝ (fun x => u x + t * v x) =ᶠ[𝓝 z]
      (fun x => fderiv ℝ u x + t • fderiv ℝ v x) := by
    filter_upwards [hu,hv] with x hx hy
    exact ((hx.differentiableAt (by simp)).hasFDerivAt.add
      ((hy.differentiableAt (by simp)).hasFDerivAt.const_smul t)).fderiv
  have hu₀ : ContDiffAt ℝ ∞ u z := hu.self_of_nhds
  have hv₀ : ContDiffAt ℝ ∞ v z := hv.self_of_nhds
  have hu₁ : ContDiffAt ℝ ∞ (fderiv ℝ u) z := hu₀.fderiv_right (by simp)
  have hv₁ : ContDiffAt ℝ ∞ (fderiv ℝ v) z := hv₀.fderiv_right (by simp)
  have hd : HasFDerivAt (fun x => fderiv ℝ u x + t • fderiv ℝ v x)
      (jet u z + t • jet v z) z :=
    (hu₁.differentiableAt (by simp)).hasFDerivAt.add
      ((hv₁.differentiableAt (by simp)).hasFDerivAt.const_smul t)
  exact (hd.congr_of_eventuallyEq he).fderiv


/-- Zero extension outside each chart, as required by LocalKahler. -/
def deformed (B : Forms n Y) (a : ℝ) (u : Y → ℝ) : Forms n Y :=
  fun c => c.dom.indicator (perturb B u a c)

private lemma affine_ratio {u : Y → ℝ} (hu : SmoothPotential (n := n) u)
    (hf : SmoothPotential (n := n) f) (B : Forms n Y) (a t : ℝ) (y : Y) :
    ratio B B (fun w => u w + t * f w) a y =
      ratio B (deformed B a u) f (t * a) y := by
  let c := patchAt (n := n) y
  let z := reader c y
  have hy : y ∈ chartSet c := (Classical.choose_spec (smoothPatchCover (n := n) y)).2
  have hz : z ∈ c.dom := (readSpec c hy).1
  have hs {g : Y → ℝ} (hg : SmoothPotential (n := n) g) :
      ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ (g ∘ c.param) x := by
    filter_upwards [c.openDom.mem_nhds hz] with x hx
    exact (hg.2 c).contDiffAt (c.openDom.mem_nhds hx)
  have hj := jet_add_line (hs hu) (hs hf) t
  have he : perturb B (fun w => u w + t * f w) a c z =
      perturb (deformed B a u) f (t * a) c z := by
    have h0 : deformed B a u c z = perturb B u a c z := Set.indicator_of_mem hz _
    apply ContinuousLinearMap.ext
    intro p
    apply ContinuousLinearMap.ext
    intro q
    change B c z p q + a * (jet (fun x => (u ∘ c.param) x + t * (f ∘ c.param) x) z q
      (Complex.I • p) - jet (fun x => (u ∘ c.param) x + t * (f ∘ c.param) x) z p
      (Complex.I • q)) = deformed B a u c z p q + t * a * delta (f ∘ c.param) z p q
    rw [h0,hj]
    change B c z p q + a * ((jet (u ∘ c.param) z q (Complex.I • p) +
      t * jet (f ∘ c.param) z q (Complex.I • p)) -
      (jet (u ∘ c.param) z p (Complex.I • q) + t * jet (f ∘ c.param) z p (Complex.I • q))) =
      B c z p q + a * delta (u ∘ c.param) z p q + t * a * delta (f ∘ c.param) z p q
    rw [delta_apply,delta_apply]
    unfold jet
    ring
  exact congrArg (fun D => volumeCoefficient D / volumeCoefficient (B c z)) he

def linearizedDensity (B : Forms n Y) (a : ℝ) (u f : Y → ℝ) (y : Y) : ℝ :=
  deriv (fun t => ratio B B (fun w => u w + t * f w) a y) 0

lemma linearized_formula (hB : Kahler B) (a : ℝ) {u : Y → ℝ}
    (hu : SmoothPotential (n := n) u) (hA : Kahler (deformed B a u))
    (hf : SmoothPotential (n := n) f) :
    linearizedDensity B a u f = fun y => a * linearize B (deformed B a u) f y := by
  funext y
  let r := fun s => ratio B (deformed B a u) f s y
  have hr : HasDerivAt r (linearize B (deformed B a u) f y) ((0 : ℝ) * a) := by
    rw [zero_mul]
    exact ratio_deriv hB hA hf y
  have ht : HasDerivAt (fun t => t * a) a 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).mul_const a
    rw [one_mul] at h
    exact h
  rw [mul_comm a]
  apply HasDerivAt.deriv
  apply (hr.comp 0 ht).congr_of_eventuallyEq
  exact Eventually.of_forall (fun t => affine_ratio hu hf B a t y)

/-- Symmetry of the derivative of the Monge–Ampère density in potential coordinates.
    The scale a is arbitrary. The proof includes complex dimension zero. -/
theorem linearizedMongeAmpereSymmetry (hB : Kahler B) (a : ℝ) {u : Y → ℝ}
    (hu : SmoothPotential (n := n) u) (hA : Kahler (deformed B a u))
    (hf : SmoothPotential (n := n) f) (hv : SmoothPotential (n := n) v) :
    (∫ y, v y * linearizedDensity B a u f y ∂dV B) =
      ∫ y, f y * linearizedDensity B a u v y ∂dV B := by
  rw [linearized_formula hB a hu hA hf,linearized_formula hB a hu hA hv]
  simp only [mul_left_comm (v _) a, mul_left_comm (f _) a, integral_const_mul]
  rw [green_symmetry hB hA hf hv]

end ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
end
