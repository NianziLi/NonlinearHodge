import ComplexFiberBundle.Geometry.Mabuchi.OrbitVolumeRatio
import ComplexFiberBundle.Geometry.Mabuchi.ScalarOnPerturbation

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {om : Forms n Y}

open Asymptotics

/-- If the time derivative vanishes at the center, it is small
throughout a product neighborhood, hence the function changes slowly. -/
theorem small_deriv_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → ℝ} {x : E}
    (hs : ContDiffAt ℝ ∞ (fun p : ℝ × E => f p.1 p.2) (0,x))
    (hd : HasDerivAt (fun t => f t x) 0 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℝ × E in 𝓝 (0,x), DifferentiableAt ℝ (fun t => f t p.2) p.1 ∧
      ‖deriv (fun t => f t p.2) p.1‖ ≤ ε := by
  let g := fun p : ℝ × E => f p.1 p.2
  let v : ℝ × E := (1,0)
  have ht (p : ℝ × E) : HasDerivAt (fun t => (t,p.2)) v p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hc : ContinuousAt (fun p => fderiv ℝ g p v) (0,x) :=
    (hs.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
  have hg : DifferentiableAt ℝ g (0,x) := hs.differentiableAt (by simp)
  have he : fderiv ℝ g (0,x) v = 0 := by
    have ha := hg.hasFDerivAt.comp_hasDerivAt 0 (ht (0,x))
    exact ha.unique hd
  have hb : ‖fderiv ℝ g (0,x) v‖ < ε := by rwa [he,norm_zero]
  filter_upwards [(hs.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp),
    hc.norm.eventually (gt_mem_nhds hb)] with p hp hp'
  have hx' : DifferentiableAt ℝ g p := hp.differentiableAt (by simp)
  have h := hx'.hasFDerivAt.comp_hasDerivAt p.1 (ht p)
  exact ⟨h.differentiableAt,h.deriv.symm ▸ le_of_lt hp'⟩

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y]

/-- Compactness makes smallness in each chart uniform in the space variable. -/
theorem patch_uniform {P : ℝ → Y → Prop}
    (h : ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ᶠ p : ℝ × Coord n in 𝓝 (0,x),
      P p.1 (c.param p.2)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ y, P s y := by
  suffices hh : ∀ᶠ s in 𝓝 (0:ℝ), ∀ y ∈ (univ : Set Y), P s y from
    hh.mono fun _ hs y => hs y (mem_univ _)
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro y _
  obtain ⟨c,z,hz,rfl⟩ := patch_cover (n := n) y
  obtain ⟨r,hr,hr'⟩ := patchInverse c
  have hm : c.param z ∈ c.param '' c.dom := mem_image_of_mem c.param hz
  have hrz : ContinuousAt (fun p : ℝ × Y => r p.2) (0,c.param z) :=
    (hr' _ hm).2.2.continuousAt.comp (f := Prod.snd) continuousAt_snd
  have ht : Tendsto (fun p : ℝ × Y => (p.1,r p.2)) (𝓝 (0,c.param z)) (𝓝 (0,z)) := by
    have h' := (continuousAt_fst.prodMk hrz).tendsto
    simpa only [hr z hz] using h'
  filter_upwards [ht.eventually (h c z hz),
    continuousAt_snd.eventually (c.openImage.eventually_mem hm)] with p hp hp'
  change P p.1 (c.param (r p.2)) at hp
  rwa [(hr' _ hp').2.1] at hp

theorem patch_small_linear {F : ℝ → Y → ℝ}
    (h0 : ∀ y, F 0 y = 0)
    (hs : ∀ c : Patch n Y, ∀ x ∈ c.dom,
      ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => F p.1 (c.param p.2)) (0,x))
    (hd : ∀ y, HasDerivAt (fun s => F s y) 0 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ y, |F s y| ≤ ε * |s| := by
  have hu : ∀ᶠ s in 𝓝 (0:ℝ), ∀ y, DifferentiableAt ℝ (fun t => F t y) s ∧
      ‖deriv (fun t => F t y) s‖ ≤ ε := by
    apply patch_uniform (n := n)
    intro c x hx
    exact small_deriv_near (f := fun t z => F t (c.param z)) (hs c x hx)
      (hd (c.param x)) hε
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with s hs' y
  have H (t) (ht : t ∈ Metric.ball (0:ℝ) r) := hsub ht y
  have hh := (convex_ball (0:ℝ) r).norm_image_sub_le_of_norm_deriv_le
    (f := fun t => F t y) (fun t ht => (H t ht).1) (fun t ht => (H t ht).2)
    (Metric.mem_ball_self hr) hs'
  simpa only [h0,sub_zero,Real.norm_eq_abs] using hh

theorem patch_small_constant {F : ℝ → Y → ℝ}
    (h0 : ∀ y, F 0 y = 0)
    (hs : ∀ c : Patch n Y, ∀ x ∈ c.dom,
      ContinuousAt (fun p : ℝ × Coord n => F p.1 (c.param p.2)) (0,x))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ y, |F s y| ≤ ε := by
  apply patch_uniform (n := n)
  intro c x hx
  have he : |F 0 (c.param x)| < ε := by rwa [h0,abs_zero]
  exact ((hs c x hx).abs.eventually (gt_mem_nhds he)).mono fun _ h => le_of_lt h

theorem little_integral {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ] {F : ℝ → Z → ℝ}
    {g : ℝ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝 (0:ℝ), ∀ y, |F s y| ≤ ε * |g s|) :
    (fun s => ∫ y, |F s y| ∂μ) =o[𝓝 (0:ℝ)] g := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hp : 0 < μ.real univ + 1 := by positivity
  filter_upwards [h (ε / (μ.real univ + 1)) (div_pos hε hp)] with s hs
  have hb : ∀ᵐ y ∂μ, ‖|F s y|‖ ≤ (ε / (μ.real univ + 1)) * |g s| := by
    filter_upwards with y
    simpa only [Real.norm_eq_abs,abs_abs] using hs y
  refine (norm_integral_le_of_norm_le_const hb).trans ?_
  rw [Real.norm_eq_abs]
  calc
    _ = ε / (μ.real univ + 1) * μ.real univ * |g s| := by ring
    _ ≤ ε / (μ.real univ + 1) * (μ.real univ + 1) * |g s| := by gcongr; linarith
    _ = _ := by rw [div_mul_cancel₀ _ hp.ne']

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end


noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {om : Forms n Y}

open Asymptotics OrbitMinimum

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  (ho : Kahler om)

omit [T2Space Y] [CompactSpace Y] in
include ho in
theorem volumeRatio_self (y : Y) : volumeRatio om om y = 1 := by
  obtain ⟨c,x,hx,rfl⟩ := patch_cover (n := n) y
  obtain ⟨h,hj,hp,_⟩ := (ho.1 c).2.2 x hx
  rw [volumeRatio_chart ho ho c hx,
    div_self (KahlerVolumeOrientation.positiveVolumeCoefficient _ h hj hp).ne']

omit [T2Space Y] in
include ho in
theorem perturb_ratio_smooth (a : Scalar n Y) (c : Patch n Y) {x : Coord n}
    (hx : x ∈ c.dom) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Coord n =>
      volumeRatio om (perturbForm om a q.1) (c.param q.2)) (0,x) := by
  have ha := perturbForm_smooth ho a c 0 x hx
  have hb : ContDiffAt ℝ ∞ (fun q : ℝ × Coord n => om c q.2) (0,x) :=
    ((ho.1 c).1.contDiffAt (c.openDom.mem_nhds hx)).comp _ contDiffAt_snd
  obtain ⟨h,hj,hp,_⟩ := (ho.1 c).2.2 x hx
  have hc := KahlerVolumeOrientation.positiveVolumeCoefficient _ h hj hp
  apply (((coeffSmooth _).comp _ ha).div ((coeffSmooth _).comp _ hb) hc.ne').congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (perturbForm_regular ho a),
    continuousAt_snd.eventually (c.openDom.eventually_mem hx)] with q hq hq'
  exact volumeRatio_chart ho hq.2.1 c hq'

omit [T2Space Y] in
include ho in
theorem perturb_ratio_uniform (a : Scalar n Y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ y, |volumeRatio om (perturbForm om a s) y - 1| ≤ ε := by
  apply patch_small_constant (n := n)
    (F := fun s y => volumeRatio om (perturbForm om a s) y - 1) _ _ hε
  · intro y
    rw [perturbForm_zero ho a,volumeRatio_self ho,sub_self]
  · intro c x hx
    exact (perturb_ratio_smooth ho a c hx).continuousAt.sub continuousAt_const

include ho in
theorem perturb_ratio_little (a : Scalar n Y) :
    (fun s => ∫ y, |volumeRatio om (perturbForm om a s) y - 1| ∂kahlerVolume om)
      =o[𝓝 (0:ℝ)] (fun _ => (1:ℝ)) := by
  let : IsFiniteMeasure (kahlerVolume om) := volume_finite ho
  apply little_integral (F := fun s y => volumeRatio om (perturbForm om a s) y - 1)
  intro ε hε
  simpa only [abs_one,mul_one] using perturb_ratio_uniform ho a hε

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
