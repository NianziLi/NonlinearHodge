import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.ChernMetricWithUnitaryLifts
import NonlinearBKNMorphism.Geometry.KahlerFibrations.FrameTransport

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {x : Coord n} {f g h : Coord n → ℝ} {W : Coord n → Coord n}

/-- Logarithmic velocity of a local fiber coordinate for the lifted flow. -/
def generatorLog (f h : Coord n → ℝ) (W : Coord n → Coord n) (x : Coord n) : ℂ :=
  (Real.pi : ℂ) * ((fderiv ℝ f x (W x) : ℂ) -
    Complex.I * (fderiv ℝ f x (Complex.I • W x) : ℂ) + 2 * Complex.I * (h x : ℂ))

/-- The Hamiltonian equation cancels the antiholomorphic part of the
derivative. The resulting differential is the complex-linear extension
of the differential of the real logarithmic speed. -/
theorem generatorLog_hol (hf : ContDiffAt ℝ ∞ f x) (hh : ContDiffAt ℝ ∞ h x)
    (hW : DifferentiableAt ℂ W x)
    (hd : ∀ v, fderiv ℝ h x v = curvature f x (W x) v) :
    DifferentiableAt ℂ (generatorLog f h W) x := by
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have d := (hdf.differentiableAt (by simp)).hasFDerivAt
  have e := hW.hasFDerivAt.restrictScalars ℝ
  have a := Complex.ofRealCLM.hasFDerivAt.comp x (d.clm_apply e)
  have b := Complex.ofRealCLM.hasFDerivAt.comp x (d.clm_apply (e.fun_const_smul Complex.I))
  have c := Complex.ofRealCLM.hasFDerivAt.comp x (hh.differentiableAt (by simp)).hasFDerivAt
  have ds := ((a.fun_sub (b.const_mul Complex.I)).fun_add
    (c.const_mul (2 * Complex.I))).const_mul (Real.pi : ℂ)
  have hs : DifferentiableAt ℝ (generatorLog f h W) x := ds.differentiableAt
  let A : StrongDual ℝ (Coord n) :=
    (fderiv ℝ f x).comp ((fderiv ℂ W x).restrictScalars ℝ) +
      (fderiv ℝ (fderiv ℝ f) x).flip (W x)
  refine (differentiableAt_iff_restrictScalars ℝ hs).mpr
    ⟨(Real.pi : ℂ) • (StrongDual.extendRCLike A : StrongDual ℂ (Coord n)), ?_⟩
  have eq : fderiv ℝ (generatorLog f h W) x = _ := ds.fderiv
  rw [eq]
  apply ContinuousLinearMap.ext
  intro v
  change (Real.pi : ℂ) * ((A v : ℂ) - Complex.I * (A (Complex.I • v) : ℂ)) = _
  simp only [A, add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.flip_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, map_smul, hd, curvature,
    hf.isSymmSndFDerivAt (by simp) (Complex.I • v) (W x)]
  push_cast
  ring

/-- Complex smoothness in a coordinate neighborhood. -/
theorem generatorLog_smooth (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hh : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ h y)
    (hW : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ W y)
    (hd : ∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ h y v = curvature f y (W y) v) :
    ContDiffAt ℂ ∞ (generatorLog f h W) x := by
  have he : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (generatorLog f h W) y := by
    filter_upwards [hf, hh, hW, hd] with y h₁ h₂ h₃ h₄
    exact generatorLog_hol h₁ h₂ h₃ h₄
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp he
  have hu : DifferentiableOn ℂ (generatorLog f h W) U :=
    fun _ hy => (show DifferentiableAt ℂ _ _ from hU hy).differentiableWithinAt
  exact (NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_contDiffOn_complex
    ho hu).contDiffAt (ho.mem_nhds hx)

/-- The logarithmic derivative of a frame transition is recovered
from its real height by complex linearity. -/
theorem height_log_derivative {τ : Coord n → ℂ} (ht : ContDiffAt ℂ ∞ τ x)
    (hn : τ x ≠ 0) (v : Coord n) :
    (Real.pi : ℂ) * ((fderiv ℝ (height ∘ τ) x v : ℂ) -
      Complex.I * (fderiv ℝ (height ∘ τ) x (Complex.I • v) : ℂ)) =
      fderiv ℂ τ x v / τ x := by
  obtain ⟨l, hl, he⟩ := log_germ ht hn
  have dl := (hl.differentiableAt (by simp)).hasFDerivAt
  have df := (Complex.reCLM.hasFDerivAt.comp x (dl.restrictScalars ℝ)).const_smul
    (Real.pi)⁻¹
  have hlog : height ∘ τ =ᶠ[𝓝 x] (Real.pi)⁻¹ • (Complex.reCLM ∘ l) := by
    filter_upwards [he] with z hz
    simp only [Function.comp_apply, hz, height, Complex.norm_exp, Real.log_exp,
      Pi.smul_apply, Complex.reCLM_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hlog.fderiv_eq, df.fderiv, (dl.cexp.congr_of_eventuallyEq he).fderiv, he.self_of_nhds]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, map_smul,
    smul_eq_mul, Complex.I_mul_re, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  push_cast
  calc
    _ = ((fderiv ℂ l x v).re : ℂ) + ((fderiv ℂ l x v).im : ℂ) * Complex.I := by
      have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
      ring
    _ = _ := Complex.re_add_im _

/-- Changing the holomorphic fiber coordinate by τ adds the
logarithmic derivative of τ along W to the infinitesimal multiplier. -/
theorem generatorLog_change {τ : Coord n → ℂ} (ht : ContDiffAt ℂ ∞ τ x) (hn : τ x ≠ 0)
    (hf : ContDiffAt ℝ ∞ f x) (he : g =ᶠ[𝓝 x] f + height ∘ τ)
    (h : Coord n → ℝ) (W : Coord n → Coord n) :
    generatorLog g h W x = generatorLog f h W x + fderiv ℂ τ x (W x) / τ x := by
  have hh := (height_phase_germ ht hn).1
  unfold generatorLog
  rw [he.fderiv_eq, fderiv_add (hf.differentiableAt (by simp)) (hh.differentiableAt (by simp)),
    ← height_log_derivative ht hn]
  simp only [add_apply, Complex.ofReal_add]
  ring

theorem generatorLog_re (f h : Coord n → ℝ) (W : Coord n → Coord n) (x : Coord n) :
    (generatorLog f h W x).re = Real.pi * fderiv ℝ f x (W x) := by
  simp [generatorLog]

/-- The period-one fiber coordinate has speed df(JW)/2 - h. -/
theorem generatorLog_angular (f h : Coord n → ℝ) (W : Coord n → Coord n) (x : Coord n) :
    -(generatorLog f h W x).im / (2 * Real.pi) =
      fderiv ℝ f x (Complex.I • W x) / 2 - h x := by
  simp [generatorLog]
  field_simp
  ring

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι : Type*} {H : LineAtlas n Y ι} {om : Forms n Y}
  {f : ι → Y → ℝ}

/-- Differentiate a locally defined observable along the real orbit,
using any base chart that contains the endpoint at time t. -/
theorem HolFlow.chart_deriv (F : HolFlow n Y) (c : Patch n Y) (t : ℝ) (y : Y)
    {x : Coord n} (hx : x ∈ c.dom) (hy : c.param x = (F.φ t).e y)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Y → E}
    (hg : DifferentiableAt ℝ (g ∘ c.param) x) :
    HasDerivAt (fun s => g ((F.φ s).e y)) (fderiv ℝ (g ∘ c.param) x (F.W c x)) t := by
  have hc : (F.φ t).e y ∈ chartSet c := ⟨x, hx, hy⟩
  have hr : reader c ((F.φ t).e y) = x := by
    rw [← hy]
    exact (Classical.choose_spec (patchInverse c)).1 x hx
  rw [← hr] at hg ⊢
  apply (hg.hasFDerivAt.comp_hasDerivAt t (F.velocity c t y hc)).congr_of_eventuallyEq
  filter_upwards [(F.continuous_curve y).continuousAt (c.openImage.mem_nhds hc)] with u hu
  exact congrArg g (readSpec c hu).2.1.symm

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

/-- Compatibility of coordinate velocities is forced by differentiation
of the same orbit in both charts. -/
theorem HolFlow.velocity_transition (F : HolFlow n Y) (c d : Patch n Y) {x : Coord n}
    (hx : x ∈ c.dom) (hd : c.param x ∈ chartSet d) :
    fderiv ℝ (changeParam c d) x (F.W c x) = F.W d (changeParam c d x) := by
  have hv := F.chart_deriv c 0 (c.param x) hx (F.zero _).symm (g := reader d)
    ((transition_data c d hx hd).2.1.restrictScalars ℝ)
  have hw := F.velocity d 0 (c.param x) (by rw [F.zero]; exact hd)
  rw [F.zero] at hw
  exact hv.unique hw

/-- The multiplier in a fixed line frame is independent of the
holomorphic parametrization of the base. -/
theorem generatorLog_base_change (F : HolFlow n Y) (hf : Metric H f) (h : Y → ℝ)
    (i : ι) (c d : Patch n Y) {x : Coord n} (hx : x ∈ c.dom)
    (hi : c.param x ∈ H.U i) (hd : c.param x ∈ chartSet d) :
    generatorLog (f i ∘ d.param) (h ∘ d.param) (F.W d) (changeParam c d x) =
      generatorLog (f i ∘ c.param) (h ∘ c.param) (F.W c) x := by
  obtain ⟨hy, hg, ht⟩ := transition_data c d hx hd
  have hi' : d.param (changeParam c d x) ∈ H.U i := by rw [← ht.self_of_nhds]; exact hi
  have he : f i ∘ c.param =ᶠ[𝓝 x] (f i ∘ d.param) ∘ changeParam c d :=
    ht.mono fun _ h' => congrArg (f i) h'
  have hj := hg.hasFDerivAt.restrictScalars ℝ
  have hs := (hf.1 i d _ hy hi').differentiableAt (by simp)
  unfold generatorLog
  rw [← F.velocity_transition c d hx hd, he.fderiv_eq, (hs.hasFDerivAt.comp x hj).fderiv,
    hj.fderiv]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', map_smul, ht.self_of_nhds]

variable [BorelSpace Y]

private theorem generatorLog_glue (F : HolFlow n Y) (hf : Metric H f) (h : Y → ℝ) :
    ∃ A : ι → Y → ℂ, ∀ i (c : Patch n Y) x, x ∈ c.dom → c.param x ∈ H.U i →
      A i (c.param x) = generatorLog (f i ∘ c.param) (h ∘ c.param) (F.W c) x := by
  choose d _hs hd using fun y : Y => smoothPatchCover (n := n) y
  refine ⟨fun i y => generatorLog (f i ∘ (d y).param) (h ∘ (d y).param)
    (F.W (d y)) (reader (d y) y), ?_⟩
  intro i c x hx hi
  exact generatorLog_base_change F hf h i c (d (c.param x)) hx hi (hd _)

/-- The Chern metric and Hamiltonian give holomorphic logarithmic
velocities in every frame, with the metric and transition derivatives
along an arbitrary orbit at an arbitrary time. -/
theorem generator_log_law (F : HolFlow n Y) (hf : Metric H f) (he : ChernEquals H om f)
    (h : Y → ℝ) (hs : ∀ c : Patch n Y, ContDiffOn ℝ ∞ (h ∘ c.param) c.dom)
    (hd : ∀ (c : Patch n Y) x, x ∈ c.dom → ∀ v,
      fderiv ℝ (h ∘ c.param) x v = om c x (F.W c x) v) :
    ∃ A, LogLaw H F f A ∧ ∀ i (c : Patch n Y) x, x ∈ c.dom → c.param x ∈ H.U i →
      A i (c.param x) = generatorLog (f i ∘ c.param) (h ∘ c.param) (F.W c) x := by
  obtain ⟨A, hA⟩ := generatorLog_glue F hf h
  refine ⟨A, ⟨?_, ?_, ?_⟩, hA⟩
  · intro i c x hx hi
    have U : ∀ᶠ z in 𝓝 x, z ∈ c.dom ∧ c.param z ∈ H.U i :=
      (c.openDom.eventually_mem hx).and ((c.hol x hx).continuousAt.eventually
        ((H.isOpen i).eventually_mem hi))
    have hg : A i ∘ c.param =ᶠ[𝓝 x] generatorLog (f i ∘ c.param) (h ∘ c.param) (F.W c) :=
      U.mono fun z hz => hA i c z hz.1 hz.2
    apply ContDiffAt.congr_of_eventuallyEq _ hg
    apply generatorLog_smooth
    · exact U.mono fun z hz => hf.1 i c z hz.1 hz.2
    · exact U.mono fun z hz => (hs c).contDiffAt (c.openDom.mem_nhds hz.1)
    · exact U.mono fun z hz => ((F.hol c).contDiffAt
        (c.openDom.mem_nhds hz.1)).differentiableAt (by simp)
    · filter_upwards [U] with z hz v
      exact (hd c z hz.1 v).trans (he i c z hz.1 hz.2 (F.W c z) v).symm
  · intro i t y hi
    obtain ⟨c, _, hc⟩ := smoothPatchCover (n := n) ((F.φ t).e y)
    obtain ⟨hx, hy, _⟩ := readSpec c hc
    have hi' : c.param (reader c ((F.φ t).e y)) ∈ H.U i := by rw [hy]; exact hi
    apply (F.chart_deriv c t y hx hy (g := f i)
      ((hf.1 i c _ hx hi').differentiableAt (by simp))).congr_deriv
    have hv := hA i c _ hx hi'
    rw [hy] at hv
    rw [hv, generatorLog_re, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  · intro i j t y hi hj
    obtain ⟨c, _, hc⟩ := smoothPatchCover (n := n) ((F.φ t).e y)
    obtain ⟨hx, hy, _⟩ := readSpec c hc
    have hi' : c.param (reader c ((F.φ t).e y)) ∈ H.U i := by rw [hy]; exact hi
    have hj' : c.param (reader c ((F.φ t).e y)) ∈ H.U j := by rw [hy]; exact hj
    have ht := H.hol i j c _ hx hi' hj'
    apply (F.chart_deriv c t y hx hy (g := H.τ i j)
      ((ht.differentiableAt (by simp)).restrictScalars ℝ)).congr_deriv
    have hs' : f j ∘ c.param =ᶠ[𝓝 (reader c ((F.φ t).e y))]
        f i ∘ c.param + height ∘ (H.τ i j ∘ c.param) := by
      have hcont := (c.hol _ hx).continuousAt
      filter_upwards [hcont ((H.isOpen i).mem_nhds hi'), hcont ((H.isOpen j).mem_nhds hj')]
        with z hzi hzj
      exact hf.2 i j _ hzi hzj
    have hu := hA i c _ hx hi'
    have hv := hA j c _ hx hj'
    have hn := H.nonzero i j _ hi' hj'
    have hchg := generatorLog_change ht hn (hf.1 i c _ hx hi') hs' (h ∘ c.param) (F.W c)
    rw [hy] at hu hv
    rw [hu, hv, hchg, add_sub_cancel_left, Function.comp_apply, hy,
      div_mul_cancel₀ _ (H.nonzero i j _ hi hj),
      ((ht.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
