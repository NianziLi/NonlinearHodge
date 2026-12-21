import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import NonlinearBKNMorphism.Geometry.KahlerFibrations.FrameTransport

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal
namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

private lemma tube {E : Type} [TopologicalSpace E] {x : E}
    {P : E × ℝ → Prop}
    (h : ∀ r ∈ Icc (0 : ℝ) 1, ∀ᶠ p in 𝓝 (x,r), P p) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ r ∈ Icc (0 : ℝ) 1, P (y,r) := by
  have hi : {x} ×ˢ Icc (0:ℝ) 1 ⊆ interior {p | P p} := by
    rintro ⟨y,r⟩ ⟨hy,hr⟩
    change y = x at hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (h r hr)
  obtain ⟨U,V,ho,_,hu,hv,e⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_Icc isOpen_interior hi
  exact ⟨U,ho,hu rfl,fun _ hy _ hr => interior_subset (e ⟨hy,hv hr⟩)⟩

private lemma unit_smooth {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {G : D → ℝ → ℂ} {x : D}
    (hs : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (Function.uncurry G) (x,r)) :
    ContDiffAt ℝ ∞ (fun y => ∫ r in Ioc (0:ℝ) 1, G y r) x := by
  apply contDiffAt_infty.mpr
  intro n
  obtain ⟨U,ho,hx,h⟩ := tube (x := x)
    (P := fun p => ContDiffAt ℝ n (Function.uncurry G) p)
    (fun r hr => (contDiffAt_infty.mp (hs r hr) n).eventually (by simp))
  have hg : ContDiffOn ℝ n (Function.uncurry G) (U ×ˢ Icc (0:ℝ) 1) :=
    fun p hp => (h p.1 hp.1 p.2 hp.2).contDiffWithinAt
  apply ContDiffOn.contDiffAt _ (ho.mem_nhds hx)
  exact ContDiffOn.parametric_integral (μ := volume) (f := G) (n := n) ho
    isCompact_Icc Ioc_subset_Icc_self hg measure_Ioc_lt_top.ne

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

private lemma unit_complex {G : E → ℝ → ℂ} {x : E}
    (hs : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (Function.uncurry G) (x,r))
    (hh : ∀ r ∈ Icc (0 : ℝ) 1, ∀ᶠ p in 𝓝 (x,r),
      DifferentiableAt ℂ (fun y => G y p.2) p.1) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (fun z => ∫ r in Ioc (0:ℝ) 1, G z r) y := by
  obtain ⟨U,ho,hx,h⟩ := tube (x := x)
    (P := fun p => ContDiffAt ℝ 1 (Function.uncurry G) p ∧
      DifferentiableAt ℂ (fun y => G y p.2) p.1)
    (fun r hr => ((hs r hr).eventually (by simp)).and (hh r hr))
  have hg : ContinuousOn (Function.uncurry G) (U ×ˢ Icc (0:ℝ) 1) :=
    fun p hp => (h p.1 hp.1 p.2 hp.2).1.continuousAt.continuousWithinAt
  have hD : ContinuousOn (fderiv ℝ (Function.uncurry G)) (U ×ˢ Icc (0:ℝ) 1) :=
    fun p hp => ((h p.1 hp.1 p.2 hp.2).1.fderiv_right
      (m := 0) (by simp)).continuousAt.continuousWithinAt
  let j := ContinuousLinearMap.inl ℝ E ℝ
  have hd : ContinuousOn (fun p : E × ℝ => fderiv ℂ (fun y => G y p.2) p.1)
      (U ×ˢ Icc (0:ℝ) 1) := by
    let R := ContinuousLinearMap.restrictScalarsIsometry ℂ E ℂ ℝ ℝ
    apply R.isEmbedding.isInducing.continuousOn_iff.mpr
    apply (hD.clm_comp (continuousOn_const (c := j))).congr
    intro p hp
    have h1 := (h p.1 hp.1 p.2 hp.2)
    have hj : HasFDerivAt (fun y : E => (y,p.2)) j p.1 :=
      (hasFDerivAt_id (𝕜 := ℝ) _).prodMk (hasFDerivAt_const _ _)
    have hc := (h1.1.differentiableAt (by simp)).hasFDerivAt.comp p.1 hj
    exact (h1.2.fderiv_restrictScalars ℝ).symm.trans hc.fderiv
  filter_upwards [ho.mem_nhds hx] with y hy
  exact (hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := volume) (F := G) (𝕜 := ℂ) (ho.mem_nhds hy)
    isCompact_Icc measurableSet_Ioc measure_Ioc_lt_top.ne Ioc_subset_Icc_self hg
    (fun r hr z hz => (h z hz r hr).2.differentiableWithinAt) hd).differentiableAt

variable {F : ℝ → E → ℂ} {t : ℝ} {x : E}

private lemma scaled_time {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) :
    r * t ∈ uIcc (0:ℝ) t := by
  rcases le_total 0 t with h|h
  · rw [uIcc_of_le h]
    exact ⟨mul_nonneg hr.1 h, mul_le_of_le_one_left h hr.2⟩
  · rw [uIcc_of_ge h]
    exact ⟨by simpa using mul_le_mul_of_nonpos_right hr.2 h, mul_nonpos_of_nonneg_of_nonpos hr.1 h⟩

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private lemma scaled_integral (F : ℝ → E → ℂ) (t : ℝ) (x : E) :
    (∫ r in (0:ℝ)..t, F r x) = t • ∫ r in Ioc (0:ℝ) 1, F (r*t) x := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simpa only [zero_mul,one_mul] using
    (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) (fun r => F r x) t).symm

/-- Holomorphic dependence on the initial condition on a neighbourhood
of that condition. The time interval may have either orientation. -/
theorem holomorphic_flow_integral_eventually
    (hs : ∀ s ∈ uIcc 0 t, ContDiffAt ℝ ∞ (Function.uncurry F) (s,x))
    (hh : ∀ s ∈ uIcc 0 t, ∀ᶠ p in 𝓝 (s,x), DifferentiableAt ℂ (F p.1) p.2) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (fun z => ∫ r in (0:ℝ)..t, F r z) y := by
  let G : E → ℝ → ℂ := fun y r => F (r*t) y
  have h1 : ∀ r ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 (Function.uncurry G) (x,r) := by
    intro r hr
    have h : ContDiffAt ℝ 1 (fun p : E × ℝ => (p.2*t,p.1)) (x,r) :=
      (contDiffAt_snd.mul contDiffAt_const).prodMk contDiffAt_fst
    exact ((hs _ (scaled_time hr t)).of_le (by simp)).comp (x,r) h
  have h2 : ∀ r ∈ Icc (0:ℝ) 1, ∀ᶠ p in 𝓝 (x,r), DifferentiableAt ℂ (fun y => G y p.2) p.1 := by
    intro r hr
    have h : ContinuousAt (fun p : E × ℝ => (p.2*t,p.1)) (x,r) :=
      (continuousAt_snd.mul continuousAt_const).prodMk continuousAt_fst
    exact h.tendsto.eventually (hh _ (scaled_time hr t))
  filter_upwards [unit_complex h1 h2] with y hy
  simp only [scaled_integral F t]
  exact hy.const_smul t

/-- The time primitive of a smooth integrand is smooth jointly in time
and initial condition, and complex differentiable in the initial
condition whenever the time slices are holomorphic locally. -/
theorem holomorphic_flow_integral
    (hs : ∀ s ∈ uIcc 0 t, ContDiffAt ℝ ∞ (Function.uncurry F) (s,x))
    (hh : ∀ s ∈ uIcc 0 t, ∀ᶠ p in 𝓝 (s,x), DifferentiableAt ℂ (F p.1) p.2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E => ∫ r in (0:ℝ)..p.1, F r p.2) (t,x) ∧
      DifferentiableAt ℂ (fun y => ∫ r in (0:ℝ)..t, F r y) x := by
  refine ⟨?_,(holomorphic_flow_integral_eventually hs hh).self_of_nhds⟩
  let G : (ℝ × E) → ℝ → ℂ := fun p r => F (r*p.1) p.2
  have hg : ∀ r ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ (Function.uncurry G) ((t,x),r) := by
    intro r hr
    have hc : ContDiffAt ℝ ∞ (fun p : (ℝ × E) × ℝ => (p.2*p.1.1,p.1.2)) ((t,x),r) :=
      (contDiffAt_snd.mul contDiffAt_fst.fst).prodMk contDiffAt_fst.snd
    exact (hs _ (scaled_time hr t)).comp ((t,x),r) hc
  simp only [scaled_integral F]
  exact contDiffAt_fst.smul (unit_smooth hg)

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
  [MeasurableSpace Y] {ι : Type*} {H : LineAtlas n Y ι}
  {f : ι → Y → ℝ} {F : HolFlow n Y}
  {A : ι → Y → ℂ} {δ : ℝ} {i j : ι} {t : ℝ}
  {x : Coord n} {c : Patch n Y}

private lemma endpoint_continuous (F : HolFlow n Y) (t : ℝ) (hx : x ∈ c.dom) :
    ContinuousAt (fun p : ℝ × Coord n => (F.φ p.1).e (c.param p.2)) (t,x) :=
  F.continuous.continuousAt.comp
    (continuousAt_fst.prodMk ((c.hol _ hx).continuousAt.comp continuousAt_snd))

variable [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [BorelSpace Y]

/-- Composition with the moving endpoint is jointly smooth and is
holomorphic in the initial condition for each fixed time. -/
private lemma endpoint_regular {a : Y → ℂ} (hx : x ∈ c.dom)
    (ha : ∀ (d : Patch n Y) z, z ∈ d.dom → d.param z = (F.φ t).e (c.param x) →
      ContDiffAt ℂ ∞ (a ∘ d.param) z) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => a ((F.φ p.1).e (c.param p.2))) (t,x) ∧
    DifferentiableAt ℂ (fun y => a ((F.φ t).e (c.param y))) x := by
  obtain ⟨d,_,hd⟩ := smoothPatchCover (n := n) ((F.φ t).e (c.param x))
  obtain ⟨hz,he,hr⟩ := readSpec d hd
  have h := ha d _ hz he
  have hh := (endpoint_continuous F t hx).eventually (d.openImage.eventually_mem hd)
  constructor
  · refine ((h.restrict_scalars ℝ).comp (t,x) (F.smooth c d t x hx hd)).congr_of_eventuallyEq ?_
    filter_upwards [hh] with p hp
    exact congrArg a (readSpec d hp).2.1.symm
  · have hφ : DifferentiableAt ℂ (fun y => reader d ((F.φ t).e (c.param y))) x :=
      mdifferentiableAt_iff_differentiableAt.mp
        (hr.comp x (((F.φ t).hol _).comp x (c.hol _ hx)))
    refine ((h.differentiableAt (by simp)).comp x hφ).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun y => (t,y)) x := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually hh] with y hy
    exact congrArg a (readSpec d hy).2.1.symm

theorem frame_transition_joint (c : Patch n Y) (hx : x ∈ c.dom)
    (hi : (F.φ t).e (c.param x) ∈ H.U i) (hj : (F.φ t).e (c.param x) ∈ H.U j) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => H.τ i j ((F.φ p.1).e (c.param p.2))) (t,x) :=
  (endpoint_regular (a := H.τ i j) (F := F) (t := t) hx
    (fun d z hz he => H.hol i j d z hz (he.symm ▸ hi) (he.symm ▸ hj))).1

private lemma LogLaw.endpoint (law : LogLaw H F f A) (hx : x ∈ c.dom)
    (hi : (F.φ t).e (c.param x) ∈ H.U i) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => A i ((F.φ p.1).e (c.param p.2))) (t,x) ∧
    DifferentiableAt ℂ (fun y => A i ((F.φ t).e (c.param y))) x :=
  endpoint_regular (a := A i) (F := F) (t := t) hx
    (fun d z hz he => law.hol i d z hz (he.symm ▸ hi))

/-- Smooth time primitive in a fixed frame. The complex smoothness
in the initial coordinate is obtained from a neighbourhood of complex
differentiability, with no assumption on dependence of the frame on time. -/
theorem LogLaw.regular (law : LogLaw H F f A) (hi : Stays H F δ i (c.param x))
    (ht : |t| < δ) (hx : x ∈ c.dom) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => orbitIntegral F A i p.1 (c.param p.2)) (t,x) ∧
    ContDiffAt ℂ ∞ (fun z => orbitIntegral F A i t (c.param z)) x := by
  let G : ℝ → Coord n → ℂ := fun r y => A i ((F.φ r).e (c.param y))
  have hw (r) (hr : r ∈ uIcc 0 t) : (F.φ r).e (c.param x) ∈ H.U i :=
    hi r (abs_window (by simpa using (abs_nonneg _).trans_lt ht) ht r hr)
  have hs : ∀ r ∈ uIcc 0 t, ContDiffAt ℝ ∞ (Function.uncurry G) (r,x) :=
    fun r hr => (law.endpoint hx (hw r hr)).1
  have hh : ∀ r ∈ uIcc 0 t, ∀ᶠ p in 𝓝 (r,x), DifferentiableAt ℂ (G p.1) p.2 := by
    intro r hr
    have hc : ContinuousAt (fun p : ℝ × Coord n => p.2) (r,x) := continuousAt_snd
    filter_upwards [hc.eventually (c.openDom.eventually_mem hx),
      (endpoint_continuous F r hx).eventually ((H.isOpen i).eventually_mem (hw r hr))]
      with p hp hp'
    exact (law.endpoint (c := c) hp hp').2
  refine ⟨(holomorphic_flow_integral hs hh).1,?_⟩
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (holomorphic_flow_integral_eventually hs hh)
  have hu : DifferentiableOn ℂ (fun z => orbitIntegral F A i t (c.param z)) U :=
    fun _ hz => (show DifferentiableAt ℂ _ _ from hU hz).differentiableWithinAt
  exact (NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_contDiffOn_complex
    ho hu).contDiffAt (ho.mem_nhds hx)

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
