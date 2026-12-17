import ComplexFiberBundle.Geometry.Mabuchi.BBTestRegular
import ComplexFiberBundle.Geometry.Mabuchi.AxisOrbitPotential
import ComplexFiberBundle.Geometry.Mabuchi.StripApproximationData
import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeBounds
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set MeasureTheory Metric
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open OrbitMinimum Delta WeakGeodesic
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open private timeDirection from ComplexFiberBundle.Geometry.Mabuchi.PotentialTimeCalculus

private theorem uniform_of_joint {Y ι : Type} [TopologicalSpace Y] [CompactSpace Y]
    {l : Filter ι} [l.NeBot] {u : ι → Y → ℝ} {v : Y → ℝ}
    (h : ∀ y, Tendsto (fun p : ι × Y => u p.1 p.2) (l ×ˢ 𝓝 y) (𝓝 (v y))) :
    TendstoUniformly u v l := by
  rw [← tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace,
    tendstoLocallyUniformly_iff_forall_tendsto]
  intro y
  have hv : ContinuousAt v y := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨J,hJ,V,hV,hsub⟩ := mem_prod_iff.mp (h y (ball_mem_nhds _ (half_pos hε)))
    filter_upwards [hV] with z hz
    have hz' : Tendsto (fun i => u i z) l (𝓝 (v z)) :=
      (h z).comp (tendsto_id.prodMk tendsto_const_nhds)
    refine lt_of_le_of_lt (le_of_tendsto (hz'.dist (tendsto_const_nhds (x := v y))) ?_)
      (half_lt_self hε)
    filter_upwards [hJ] with i hi
    exact (mem_ball.mp (hsub (show (i,z) ∈ J ×ˢ V from ⟨hi,hz⟩))).le
  exact ((hv.tendsto.comp tendsto_snd).prodMk_nhds (h y)).mono_right (nhds_le_uniformity _)

private theorem moving_limit {X E ι : Type} [TopologicalSpace X] [MetricSpace E]
    {D : Set X} {F : ℕ → X → E} {f : X → E}
    {l : Filter ι} {m : ι → ℕ} {p : ι → X} {x : X}
    (h : TendstoUniformlyOn F f atTop D) (hc : ∀ j, ContinuousOn (F j) D)
    (hm : Tendsto m l atTop) (hp : Tendsto p l (𝓝 x)) (hx : x ∈ D)
    (hd : ∀ᶠ i in l, p i ∈ D) : Tendsto (fun i => F (m i) (p i)) l (𝓝 (f x)) := by
  have hf := h.continuousOn (Eventually.of_forall hc).frequently
  have hs : TendstoUniformlyOn (fun i => F (m i)) f l D :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      hm.eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε)
  exact hs.tendsto_comp (hf x hx) (tendsto_nhdsWithin_iff.mpr ⟨hp,hd⟩)

variable {n : ℕ}

private theorem strip_endpoint_derivative
    {A : Coord n → Bilinear n} {f : StripPoint n → ℝ} {D : Set (Coord n)}
    {F : ℕ → StripPoint n → ℝ} (h : LocalApproximation A f D F)
    {z : Coord n} (hz : z ∈ D) :
    HasDerivWithinAt (fun t => f (t,z)) (stripD f (0,z) (1,0)) (Ioi 0) 0 ∧
    HasDerivWithinAt (fun t => f (t,z)) (stripD f (1,z) (1,0)) (Iio 1) 1 := by
  let g := fun t : ℝ => f (t,z)
  let d := fun t : ℝ => stripD f (t,z) (1,0)
  let a := fun t : ℝ => (t,z)
  let G := fun j t => F j (a t)
  let E := ContinuousLinearMap.apply ℝ ℝ ((1,0) : StripPoint n)
  let H := fun j t => fderiv ℝ (F j) (a t) (1,0)
  have hsub : Icc (0:ℝ) 1 ⊆ a ⁻¹' (Icc (0:ℝ) 1 ×ˢ D) := fun _ ht => ⟨ht,hz⟩
  have hv : TendstoUniformlyOn G g atTop (Icc (0:ℝ) 1) := (h.value.comp a).mono hsub
  have hf : TendstoUniformlyOn H d atTop (Icc (0:ℝ) 1) :=
    E.uniformContinuous.comp_tendstoUniformlyOn ((h.first.comp a).mono hsub)
  have he (j : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (G j) (H j t) t := timeDirection (h.smooth j _ ⟨ht,hz⟩)
  have hg : ContinuousOn g (Icc (0:ℝ) 1) := hv.continuousOn
    (Eventually.of_forall (fun j t ht => (he j t ht).continuousAt.continuousWithinAt)).frequently
  have hd : ContinuousOn d (Icc (0:ℝ) 1) := by
    apply hf.continuousOn
    refine (Eventually.of_forall ?_).frequently
    intro j t ht
    have h₁ := ((h.smooth j (t,z) ⟨ht,hz⟩).fderiv_right (m := 0) (by simp)).continuousAt
    have h₂ : ContinuousAt a t := continuousAt_id.prodMk continuousAt_const
    exact (E.continuous.continuousAt.comp (h₁.comp (f := a) h₂)).continuousWithinAt
  have h' (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt g (d t) t :=
    hasDerivAt_of_tendstoUniformlyOn (f := G) isOpen_Ioo (hf.mono Ioo_subset_Icc_self)
      (Eventually.of_forall (fun j x hx => he j x (Ioo_subset_Icc_self hx)))
      (fun x hx => hv.tendsto_at (Ioo_subset_Icc_self hx)) ht
  have hdiff : DifferentiableOn ℝ g (Ioo (0:ℝ) 1) :=
    fun t ht => (h' t ht).differentiableAt.differentiableWithinAt
  have hl (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      Tendsto (fun x => deriv g x) (𝓝[Ioo (0:ℝ) 1] s) (𝓝 (d s)) := by
    apply ((hd s hs).mono Ioo_subset_Icc_self).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h' t ht).deriv.symm
  have hl₀ := hl 0 (left_mem_Icc.mpr zero_le_one)
  have hl₁ := hl 1 (right_mem_Icc.mpr zero_le_one)
  rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at hl₀
  rw [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one] at hl₁
  exact ⟨(hasDerivWithinAt_Ici_of_tendsto_deriv hdiff
    ((hg _ (left_mem_Icc.mpr zero_le_one)).mono Ioo_subset_Icc_self)
    (Ioo_mem_nhdsGT zero_lt_one) hl₀).mono Ioi_subset_Ici_self,
    (hasDerivWithinAt_Iic_of_tendsto_deriv hdiff
    ((hg _ (right_mem_Icc.mpr zero_le_one)).mono Ioo_subset_Icc_self)
    (Ioo_mem_nhdsLT zero_lt_one) hl₁).mono Iio_subset_Iic_self⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] {Ω P Q : Forms n Y} {p q v : Y → ℝ}
    {ρ : ℕ → ℝ → Forms n Y} {U : ℕ → ℝ → Y → ℝ}
    {V : ℝ → Y → ℝ} {s : ℝ}

private theorem endpoint_uniform
    (ha : StripApproximation Ω V U) (hs : s ∈ Icc (0:ℝ) 1)
    (hv : ∀ (c : Patch n Y) z, z ∈ c.dom →
      stripD (localPath c V) (s,z) (1,0) = v (c.param z)) :
    TendstoUniformly (fun z : ℕ × ℝ => U z.1 z.2) (V s) (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] s) ∧
    TendstoUniformly (fun z : ℕ × ℝ => timePotential (U z.1) z.2) v
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] s) := by
  let l := (atTop : Filter ℕ) ×ˢ 𝓝[Icc (0:ℝ) 1] s
  have : (𝓝[Icc (0:ℝ) 1] s).NeBot := nhdsWithin_neBot_of_mem hs
  have h (y : Y) :
      Tendsto (fun a : (ℕ × ℝ) × Y => U a.1.1 a.1.2 a.2) (l ×ˢ 𝓝 y) (𝓝 (V s y)) ∧
      Tendsto (fun a : (ℕ × ℝ) × Y => timePotential (U a.1.1) a.1.2 a.2)
        (l ×ˢ 𝓝 y) (𝓝 (v y)) := by
    obtain ⟨c,hc,hy⟩ := smoothPatchCover (n:=n) y
    obtain ⟨hz,he,_⟩ := readSpec c hy
    obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c.openDom.mem_nhds hz)
    let K := closedBall (reader c y) r
    have hf := ha.compact c K (isCompact_closedBall _ _) hsub
    let R := fun a : (ℕ × ℝ) × Y => (a.1.2,reader c a.2)
    have hm : Tendsto (fun a : (ℕ × ℝ) × Y => a.1.1) (l ×ˢ 𝓝 y) atTop :=
      tendsto_fst.comp tendsto_fst
    have ht : Tendsto (fun a : (ℕ × ℝ) × Y => a.1.2) (l ×ˢ 𝓝 y) (𝓝[Icc (0:ℝ) 1] s) :=
      tendsto_snd.comp tendsto_fst
    have hy' : Tendsto (fun a : (ℕ × ℝ) × Y => reader c a.2) (l ×ˢ 𝓝 y) (𝓝 (reader c y)) :=
      (hc.2.continuousOn.continuousAt (c.openImage.mem_nhds hy)).tendsto.comp tendsto_snd
    have hR : Tendsto R (l ×ˢ 𝓝 y) (𝓝 (s,reader c y)) :=
      (ht.mono_right nhdsWithin_le_nhds).prodMk_nhds hy'
    have hm' : (s,reader c y) ∈ Icc (0:ℝ) 1 ×ˢ K := ⟨hs,mem_closedBall_self hr.le⟩
    have hR' : ∀ᶠ a in l ×ˢ 𝓝 y, R a ∈ Icc (0:ℝ) 1 ×ˢ K :=
      (ht.eventually self_mem_nhdsWithin).and (hy'.eventually (closedBall_mem_nhds _ hr))
    have hh : ∀ᶠ a in l ×ˢ 𝓝 y, a.2 ∈ chartSet c :=
      tendsto_snd.eventually (c.openImage.mem_nhds hy)
    constructor
    · have h₁ := moving_limit hf.value
        (fun j x hx => (hf.smooth j x hx).continuousAt.continuousWithinAt) hm hR hm' hR'
      change Tendsto _ _ (𝓝 (V s (c.param (reader c y)))) at h₁
      rw [he] at h₁
      apply h₁.congr'
      filter_upwards [hh] with a hca
      exact congrArg (U a.1.1 a.1.2) (readSpec c hca).2.1
    · have h₁ := moving_limit hf.first (fun j x hx =>
        ((hf.smooth j x hx).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt)
        hm hR hm' hR'
      let E := ContinuousLinearMap.apply ℝ ℝ ((1,0) : StripPoint n)
      have h₂ := (E.continuous.tendsto _).comp h₁
      change Tendsto _ _ (𝓝 (stripD (localPath c V) (s,reader c y) (1,0))) at h₂
      rw [hv c _ hz,he] at h₂
      apply h₂.congr'
      filter_upwards [hh,hR'] with a hca ha'
      exact (timeDirection (hf.smooth a.1.1 (R a) ha')).deriv.symm.trans
        (congrArg (timePotential (U a.1.1) a.1.2) (readSpec c hca).2.1)
  exact ⟨uniform_of_joint (fun y => (h y).1), uniform_of_joint (fun y => (h y).2)⟩

/-- The one-sided speeds of the envelope coincide with the limits of the smooth
time derivatives, uniformly on the manifold, also for times moving to the ends. -/
theorem strip_uniform_first
    (hp : Endpoint Ω p) (hq : Endpoint Ω q)
    (ha : StripApproximation Ω (envelope Ω p q) U) :
    TendstoUniformly (fun z : ℕ × ℝ => U z.1 z.2) p (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 0) ∧
    TendstoUniformly (fun z : ℕ × ℝ => U z.1 z.2) q (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 1) ∧
    TendstoUniformly (fun z : ℕ × ℝ => timePotential (U z.1) z.2) (startSpeed Ω p q)
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 0) ∧
    TendstoUniformly (fun z : ℕ × ℝ => timePotential (U z.1) z.2) (finishSpeed Ω p q)
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 1) := by
  have h₀ := endpoint_uniform (v := startSpeed Ω p q) ha (left_mem_Icc.mpr zero_le_one)
    (fun c z hz => by
      have hd := (strip_endpoint_derivative
        (ha.compact c {z} (isCompact_singleton) (singleton_subset_iff.mpr hz))
          (mem_singleton z)).1
      have hs : (0:ℝ) ∉ Ioi 0 := by simp
      exact tendsto_nhds_unique ((hasDerivWithinAt_iff_tendsto_slope' hs).mp hd)
        ((hasDerivWithinAt_iff_tendsto_slope' hs).mp (start_deriv hp hq (c.param z))))
  have h₁ := endpoint_uniform (v := finishSpeed Ω p q) ha (right_mem_Icc.mpr zero_le_one)
    (fun c z hz => by
      have hd := (strip_endpoint_derivative
        (ha.compact c {z} (isCompact_singleton) (singleton_subset_iff.mpr hz))
          (mem_singleton z)).2
      have hs : (1:ℝ) ∉ Iio 1 := by simp
      exact tendsto_nhds_unique ((hasDerivWithinAt_iff_tendsto_slope' hs).mp hd)
        ((hasDerivWithinAt_iff_tendsto_slope' hs).mp (finish_deriv hp hq (c.param z))))
  rw [funext (envelope_start hp hq)] at h₀
  rw [funext (envelope_finish hp hq)] at h₁
  exact ⟨h₀.1,h₁.1,h₀.2,h₁.2⟩

open private family_coeff_pos from ComplexFiberBundle.Geometry.Mabuchi.MabuchiFiberIntegration

private theorem tendsto_coeff {ι : Type} {l : Filter ι}
    {f : ι → Bilinear n} {A : Bilinear n}
    (h : ∀ a b, Tendsto (fun i => f i a b) l (𝓝 (A a b))) :
    Tendsto (fun i => volumeCoefficient (f i)) l (𝓝 (volumeCoefficient A)) := by
  unfold volumeCoefficient
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro σ _
  apply Tendsto.const_mul
  apply tendsto_finsetProd
  intro i _
  exact h _ _

private theorem tendsto_entry {ι : Type} {l : Filter ι}
    {f : ι → Bilinear n} {A : Bilinear n}
    (h : Tendsto f l (𝓝 A)) (a b : Coord n) :
    Tendsto (fun i => f i a b) l (𝓝 (A a b)) := by
  let E : Bilinear n →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ b).comp
    (ContinuousLinearMap.apply ℝ (Coord n →L[ℝ] ℝ) a)
  exact (E.continuous.tendsto _).comp h

/-- At the temporal faces only the spatial Hessians enter the volume ratios. -/
theorem strip_uniform_ratio
    (hU : ∀ j, PotentialPath Ω (ρ j) (U j))
    (ha : StripApproximation Ω V U) (hs : endTime s)
    (hp : RepresentsForm Ω P (V s)) :
    TendstoUniformly (fun j => volumeRatio Ω (ρ j s)) (volumeRatio Ω P) atTop := by
  have hΩ := (hU 0).base
  have hs' : s ∈ Icc (0:ℝ) 1 := by rcases hs with rfl | rfl <;> simp
  apply uniform_of_joint
  intro y
  obtain ⟨c,hc,hy⟩ := smoothPatchCover (n:=n) y
  obtain ⟨hz,he,_⟩ := readSpec c hy
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c.openDom.mem_nhds hz)
  let K := closedBall (reader c y) r
  have hf := ha.compact c K (isCompact_closedBall _ _) hsub
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 y
  let x := fun a : ℕ × Y => reader c a.2
  have hx : Tendsto x l (𝓝 (reader c y)) :=
    (hc.2.continuousOn.continuousAt (c.openImage.mem_nhds hy)).tendsto.comp tendsto_snd
  have hx' : ∀ᶠ a in l, x a ∈ K := hx.eventually (closedBall_mem_nhds _ hr)
  have hh : ∀ᶠ a in l, a.2 ∈ chartSet c :=
    tendsto_snd.eventually (c.openImage.mem_nhds hy)
  have hd (j : ℕ) : ContinuousOn (fun z => sliceH (localPath c (U j)) (s,z)) K := by
    intro z hz'
    have h₀ : ContDiffAt ℝ ∞ (fun z => localPath c (U j) (s,z)) z :=
      (hf.smooth j (s,z) ⟨hs',hz'⟩).comp z
        (show ContDiffAt ℝ ∞ (fun w : Coord n => (s,w)) z from
          contDiffAt_const.prodMk contDiffAt_id)
    exact ((h₀.fderiv_right (m := 1) (by simp)).fderiv_right
      (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hde : TendstoUniformlyOn (fun j z => sliceH (localPath c (U j)) (s,z))
      (fun z => sliceH (localPath c V) (s,z)) atTop K := hf.ends s hs
  have hl := moving_limit (E := Bilinear n)
    (F := fun j z => sliceH (localPath c (U j)) (s,z))
    (f := fun z => sliceH (localPath c V) (s,z)) hde hd
    (show Tendsto (fun a : ℕ × Y => a.1) l atTop from tendsto_fst)
    hx (mem_closedBall_self hr.le) hx'
  have ho : Tendsto (fun a => Ω c (x a)) l (𝓝 (Ω c (reader c y))) :=
    ((hΩ.1 c).1.contDiffAt (c.openDom.mem_nhds hz)).continuousAt.tendsto.comp hx
  have ht : Tendsto (fun a : ℕ × Y => volumeCoefficient (ρ a.1 s c (x a))) l
      (𝓝 (volumeCoefficient (P c (reader c y)))) := by
    apply tendsto_coeff
    intro a b
    rw [hp.2.2 c _ hz]
    have h' := (tendsto_entry ho a b).add
      (((tendsto_entry hl b (Complex.I • a)).sub
        (tendsto_entry hl a (Complex.I • b))).div_const 2)
    apply h'.congr'
    filter_upwards [hx'] with i hi
    exact ((hU i.1).equation s c (x i) (hsub hi) a b).symm
  have hd' := (coeffSmooth (Ω c (reader c y))).continuousAt.tendsto.comp ho
  have ht' := ht.div hd' (family_coeff_pos hΩ c hz).ne'
  rw [← volumeRatio_chart hΩ hp.2.1 c hz,he] at ht'
  apply ht'.congr'
  filter_upwards [hh] with a ha'
  exact (volumeRatio_chart hΩ ((hU a.1).positive s) c (readSpec c ha').1).symm.trans
    (congrArg (volumeRatio Ω (ρ a.1 s)) (readSpec c ha').2.1)

/-- All six endpoint limits used in the weak comparison of K-energy slopes. -/
theorem strip_uniform
    (hp : RepresentsForm Ω P p) (hq : RepresentsForm Ω Q q)
    (hU : ∀ j, PotentialPath Ω (ρ j) (U j))
    (ha : StripApproximation Ω (envelope Ω p q) U) :
    TendstoUniformly (fun z : ℕ × ℝ => U z.1 z.2) p (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 0) ∧
    TendstoUniformly (fun z : ℕ × ℝ => U z.1 z.2) q (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 1) ∧
    TendstoUniformly (fun z : ℕ × ℝ => timePotential (U z.1) z.2) (startSpeed Ω p q)
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 0) ∧
    TendstoUniformly (fun z : ℕ × ℝ => timePotential (U z.1) z.2) (finishSpeed Ω p q)
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] 1) ∧
    TendstoUniformly (fun j => volumeRatio Ω (ρ j 0)) (volumeRatio Ω P) atTop ∧
    TendstoUniformly (fun j => volumeRatio Ω (ρ j 1)) (volumeRatio Ω Q) atTop := by
  have hp' : Endpoint Ω p := ⟨(hU 0).base,hp.1,P,hp.2⟩
  have hq' : Endpoint Ω q := ⟨(hU 0).base,hq.1,Q,hq.2⟩
  obtain ⟨h₀,h₁,h₂,h₃⟩ := strip_uniform_first hp' hq' ha
  refine ⟨h₀,h₁,h₂,h₃,strip_uniform_ratio hU ha (Or.inl rfl) ?_,
    strip_uniform_ratio hU ha (Or.inr rfl) ?_⟩
  · rw [funext (envelope_start hp' hq')]
    exact hp
  · rw [funext (envelope_finish hp' hq')]
    exact hq

private theorem fixed_time_limit {X : Type} {f : ℕ → ℝ → X → ℝ} {w : X → ℝ}
    (hs : s ∈ Icc (0:ℝ) 1)
    (h : TendstoUniformly (fun z : ℕ × ℝ => f z.1 z.2) w
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] s)) :
    TendstoUniformly (fun j => f j s) w atTop := by
  have ht : Tendsto (fun _ : ℕ => s) atTop (𝓝[Icc (0:ℝ) 1] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,Eventually.of_forall (fun _ => hs)⟩
  exact fun a ha => (tendsto_id.prodMk ht).eventually (h a ha)

/-- At fixed endpoints the limiting speeds are continuous as well. -/
theorem strip_fixed
    (hp : RepresentsForm Ω P p) (hq : RepresentsForm Ω Q q)
    (hU : ∀ j, PotentialPath Ω (ρ j) (U j))
    (ha : StripApproximation Ω (envelope Ω p q) U) :
    Continuous (startSpeed Ω p q) ∧ Continuous (finishSpeed Ω p q) ∧
    TendstoUniformly (fun j => U j 0) p atTop ∧
    TendstoUniformly (fun j => U j 1) q atTop ∧
    TendstoUniformly (fun j => timePotential (U j) 0) (startSpeed Ω p q) atTop ∧
    TendstoUniformly (fun j => timePotential (U j) 1) (finishSpeed Ω p q) atTop := by
  obtain ⟨hu₀,hu₁,hv₀,hv₁,_,_⟩ := strip_uniform hp hq hU ha
  have hs : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have ht : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have h₀ := fixed_time_limit (f := fun j => timePotential (U j)) hs hv₀
  have h₁ := fixed_time_limit (f := fun j => timePotential (U j)) ht hv₁
  have hc (s : ℝ) (j : ℕ) : Continuous (timePotential (U j) s) :=
    (continuous_joint (Delta.smooth_time (hU j).smooth)).comp
      (show Continuous (fun y : Y => (s,y)) from continuous_const.prodMk continuous_id)
  exact ⟨h₀.continuous (Eventually.of_forall (hc 0)).frequently,
    h₁.continuous (Eventually.of_forall (hc 1)).frequently,
    fixed_time_limit (f := U) hs hu₀, fixed_time_limit (f := U) ht hu₁, h₀,h₁⟩

end ComplexFiberBundle.Geometry.Mabuchi.BB
