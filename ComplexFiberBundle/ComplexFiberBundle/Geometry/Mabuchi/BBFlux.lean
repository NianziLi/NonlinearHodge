import ComplexFiberBundle.Geometry.Mabuchi.BBTestRegular
import ComplexFiberBundle.Geometry.Mabuchi.BBGreen
import ComplexFiberBundle.Geometry.Mabuchi.BBTimeMultiplier

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open Equivariant HolomorphicVariation Orbit
open Delta
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

variable {h f g : ℝ → Y → ℝ} {χ : ℝ → ℝ} {η : Y → ℝ}

/-- Continuity of fiber integration for a moving volume form. -/
theorem path_integral_continuous (hp : PotentialPath Ω ρ U)
    (hh : Continuous (fun p : ℝ × Y => h p.1 p.2)) :
    Continuous (fun t => ∫ y, h t y ∂volumeOf (ρ t)) := by
  let _ := Orbit.volume_finite hp.base
  have hv := (continuous_ratio hp).mul hh
  have hv' := continuous_parametric_integral_of_continuous (μ:=volumeOf Ω)
    (f:=fun t y => volumeRatio Ω (ρ t) y * h t y) hv isCompact_univ
  simp only [Measure.restrict_univ] at hv'
  apply hv'.congr
  intro t
  exact ((volumeRatio_volumeOf hp.base (hp.positive t)).2.2.2 (h t)
    (hh.comp (f:=fun y => (t,y)) (continuous_const.prodMk continuous_id))).symm

theorem flux_boundary (ρ : ℝ → Forms n Y) (U : ℝ → Y → ℝ) (ht : TimeTest χ)
    (hs : SmoothPotential (n:=n) η) (h : ℝ → Y → ℝ) {t : ℝ} (hχ : χ t = 0) :
    (∫ y, h t y * D ρ U (tensorTest χ η) t y -
      tensorTest χ η t y * D ρ U h t y ∂volumeOf (ρ t)) =
    deriv χ t * ∫ y, h t y * η y ∂volumeOf (ρ t) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hh : D ρ U (tensorTest χ η) t y = χ t * D ρ U (fun _ => η) t y + deriv χ t * η y :=
    D_time_mul (Aubin.along_const hs) ht.smooth t y
  rw [hh,tensorTest,hχ]
  ring

theorem flux_green (hp : PotentialPath Ω ρ U) (ht : TimeTest χ)
    (hs : SmoothPotential (n:=n) η) (hh : SmoothAlong (n:=n) univ h) :
    flux ρ U χ η h = ∫ t in (0:ℝ)..1, χ t *
      ∫ y, η y * L ρ U h t y ∂volumeOf (ρ t) := by
  let g := tensorTest χ η
  have hg := smooth_tensor ht.smooth hs
  have h₁ := continuous_joint hh
  have h₂ := continuous_joint hg
  have h₃ := continuous_joint (smooth_L hp hh)
  have h₄ := continuous_joint (smooth_L hp hg)
  let u := fun t y => h t y * L ρ U g t y
  let v := fun t y => g t y * L ρ U h t y
  have hu : Continuous (fun p : ℝ × Y => u p.1 p.2) := h₁.mul h₄
  have hv : Continuous (fun p : ℝ × Y => v p.1 p.2) := h₂.mul h₃
  have hi := (path_integral_continuous (h:=u) hp hu).intervalIntegrable (μ:=volume) 0 1
  have hj := (path_integral_continuous (h:=v) hp hv).intervalIntegrable (μ:=volume) 0 1
  let w := fun t => ∫ y, h t y * D ρ U g t y - g t y * D ρ U h t y ∂volumeOf (ρ t)
  have hd (t : ℝ) : HasDerivAt w
      ((∫ y, u t y ∂volumeOf (ρ t)) - ∫ y, v t y ∂volumeOf (ρ t)) t := by
    have iu := volume_integrable (hp.positive t) (u:=u t)
      (hu.comp (f:=fun y => (t,y)) (continuous_const.prodMk continuous_id))
    have iv := volume_integrable (hp.positive t) (u:=v t)
      (hv.comp (f:=fun y => (t,y)) (continuous_const.prodMk continuous_id))
    rw [← integral_sub iu iv]
    exact green_time hp.base hp.smooth hp.positive hp.regular hp.equation hh hg t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=w) (fun t _ => hd t) (hi.sub hj)
  have h0 : w 0 = deriv χ 0 * ∫ y, h 0 y * η y ∂volumeOf (ρ 0) :=
    flux_boundary ρ U ht hs h ht.left
  have h1 : w 1 = deriv χ 1 * ∫ y, h 1 y * η y ∂volumeOf (ρ 1) :=
    flux_boundary ρ U ht hs h ht.right
  have hz (t : ℝ) : (∫ y, v t y ∂volumeOf (ρ t)) =
      χ t * ∫ y, η y * L ρ U h t y ∂volumeOf (ρ t) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => mul_assoc _ _ _)
  rw [intervalIntegral.integral_sub hi hj,h0,h1] at he
  simp_rw [hz] at he
  unfold flux
  unfold u g at he
  linarith only [he]

end ComplexFiberBundle.Geometry.Mabuchi.BB
end

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open Equivariant HolomorphicVariation Orbit
open Delta
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

variable {h f g : ℝ → Y → ℝ} {χ : ℝ → ℝ} {η ξ : Y → ℝ}

theorem L_add (hp : PotentialPath Ω ρ U) (hf : SmoothAlong (n:=n) univ f)
    (hg : SmoothAlong (n:=n) univ g) (t : ℝ) (y : Y) :
    L ρ U (fun s z => f s z + g s z) t y = L ρ U f t y + L ρ U g t y := by
  have ha := hp.positive t
  have h₁ := smoothSlice hf (t:=t) univ_mem
  have h₂ := smoothSlice hg (t:=t) univ_mem
  have h₀ := smoothTime hp.smooth (t:=t) univ_mem
  have h₃ : SmoothPotential (n:=n) (fun z => f t z + g t z) :=
    ⟨h₁.1.add h₂.1,fun p => (h₁.2 p).add (h₂.2 p)⟩
  have hl : lap (ρ t) (fun z => f t z + g t z) y =
      lap (ρ t) (f t) y + lap (ρ t) (g t) y := by
    let p := selectedChart n y
    let x := reader p y
    have hx : x ∈ p.dom := (readSpec p (selected_mem _)).1
    have he : p.param x = y := (readSpec p (selected_mem _)).2.1
    rw [← he,lap_chart ha h₃ p hx,lap_chart ha h₁ p hx,lap_chart ha h₂ p hx,← traceA_add]
    exact congrArg (traceA (ρ t p x)) (curv_add
      ((h₁.2 p).contDiffAt (p.openDom.mem_nhds hx)) ((h₂.2 p).contDiffAt (p.openDom.mem_nhds hx)))
  have he : gradientAction (ρ t) (acceleration ρ U t) (fun z => f t z + g t z) y =
      gradientAction (ρ t) (acceleration ρ U t) (f t) y +
      gradientAction (ρ t) (acceleration ρ U t) (g t) y :=
    Spatial.read_add (field (ρ t) (acceleration ρ U t)) h₁ h₂ y
  unfold acceleration at he
  rw [L,DD_add hp.positive hp.regular hp.smooth hf hg,ZZ_add ha h₀ h₁ h₂,he,hl,L,L]
  ring

omit [CompactSpace Y] [T2Space Y] in
theorem L_only_time (hp : PotentialPath Ω ρ U) (χ : ℝ → ℝ) (t : ℝ) (y : Y) :
    L ρ U (fun s _ => χ s) t y = deriv (deriv χ) t := by
  have ht : D ρ U (fun s _ => χ s) = fun s _ => deriv χ s :=
    funext fun s => funext (D_time ρ U χ s)
  let p := selectedChart n y
  let x := reader p y
  have hx : x ∈ p.dom := (readSpec p (selected_mem _)).1
  have he : p.param x = y := (readSpec p (selected_mem _)).2.1
  have hf : SmoothPotential (n:=n) (fun _ : Y => χ t) :=
    ⟨continuous_const,fun _ => contDiffOn_const⟩
  have hl : lap (ρ t) (fun _ => χ t) y = 0 := by
    rw [← he,lap_chart (hp.positive t) hf p hx]
    exact (congrArg (traceA (ρ t p x)) (curv_const (χ t) x)).trans (traceA_zero _)
  rw [L,ht,D_time,hl]
  simp [Z,gradientAction,Function.comp_def]

omit [CompactSpace Y] [T2Space Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [MeasurableSpace Y] in
theorem slice_continuous (hh : Continuous (fun p : ℝ × Y => h p.1 p.2)) (t : ℝ) :
    Continuous (h t) :=
  hh.comp (f:=fun y => (t,y)) (continuous_const.prodMk continuous_id)

/-- Addition of two weights on the same patch. -/
theorem flux_add (hp : PotentialPath Ω ρ U) (ht : TimeTest χ)
    (hs : SmoothPotential (n:=n) η)
    (hf : Continuous (fun p : ℝ × Y => f p.1 p.2))
    (hg : Continuous (fun p : ℝ × Y => g p.1 p.2)) :
    flux ρ U χ η (fun t y => f t y + g t y) = flux ρ U χ η f + flux ρ U χ η g := by
  let ℒ := L ρ U (tensorTest χ η)
  have hL : Continuous (fun p : ℝ × Y => ℒ p.1 p.2) :=
    continuous_joint (smooth_L hp (smooth_tensor ht.smooth hs))
  have hl (t : ℝ) : Continuous (ℒ t) := slice_continuous (h:=ℒ) hL t
  have h1 (t : ℝ) :
      (∫ y, (f t y + g t y) * ℒ t y ∂volumeOf (ρ t)) =
      (∫ y, f t y * ℒ t y ∂volumeOf (ρ t)) + ∫ y, g t y * ℒ t y ∂volumeOf (ρ t) := by
    simp_rw [add_mul]
    exact integral_add (volume_integrable (hp.positive t)
      ((slice_continuous hf t).mul (hl t))) (volume_integrable (hp.positive t)
      ((slice_continuous hg t).mul (hl t)))
  have h2 (t : ℝ) :
      (∫ y, (f t y + g t y) * η y ∂volumeOf (ρ t)) =
      (∫ y, f t y * η y ∂volumeOf (ρ t)) + ∫ y, g t y * η y ∂volumeOf (ρ t) := by
    simp_rw [add_mul]
    exact integral_add (volume_integrable (hp.positive t)
      ((slice_continuous hf t).mul hs.1)) (volume_integrable (hp.positive t)
      ((slice_continuous hg t).mul hs.1))
  have h₃ := (path_integral_continuous (h:=fun t y => f t y * ℒ t y) hp
    (hf.mul hL)).intervalIntegrable (μ:=volume) 0 1
  have h₄ := (path_integral_continuous (h:=fun t y => g t y * ℒ t y) hp
    (hg.mul hL)).intervalIntegrable (μ:=volume) 0 1
  unfold flux
  dsimp only [ℒ] at h1 h₃ h₄
  simp_rw [h1,h2]
  rw [intervalIntegral.integral_add h₃ h₄]
  ring

theorem flux_offset (hp : PotentialPath Ω ρ U) (hχ : TimeTest χ)
    (hη : SmoothPotential (n:=n) η) {ℓ : Y → ℝ} (hℓ : SmoothPotential (n:=n) ℓ)
    (hH : Continuous (fun p : ℝ × Y => h p.1 p.2)) :
    flux ρ U χ η (fun t y => h t y + ℓ y) =
      flux ρ U χ η h + ∫ t in (0:ℝ)..1, χ t *
        ∫ y, η y * L ρ U (fun _ => ℓ) t y ∂volumeOf (ρ t) := by
  rw [flux_add (g:=fun _ => ℓ) hp hχ hη hH (hℓ.1.comp continuous_snd),
    flux_green hp hχ hη (Aubin.along_const hℓ)]

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open Equivariant HolomorphicVariation Orbit
open Delta
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

variable {h : ℝ → Y → ℝ} {χ : ℝ → ℝ} {η ξ : Y → ℝ}

theorem flux_add_test (hp : PotentialPath Ω ρ U) (ht : TimeTest χ)
    (hs : SmoothPotential (n:=n) η) (hw : SmoothPotential (n:=n) ξ)
    (hf : Continuous (fun p : ℝ × Y => h p.1 p.2)) :
    flux ρ U χ (fun y => η y + ξ y) h = flux ρ U χ η h + flux ρ U χ ξ h := by
  let ℒ := L ρ U (tensorTest χ η)
  let ℳ := L ρ U (tensorTest χ ξ)
  have ha := smooth_tensor ht.smooth hs
  have hb := smooth_tensor ht.smooth hw
  have hL : Continuous (fun p : ℝ × Y => ℒ p.1 p.2) := continuous_joint (smooth_L hp ha)
  have hM : Continuous (fun p : ℝ × Y => ℳ p.1 p.2) := continuous_joint (smooth_L hp hb)
  have he : tensorTest χ (fun y => η y + ξ y) =
      fun t y => tensorTest χ η t y + tensorTest χ ξ t y :=
    funext fun t => funext fun y => mul_add _ _ _
  have he' : L ρ U (tensorTest χ (fun y => η y + ξ y)) =
      fun t y => ℒ t y + ℳ t y := by
    rw [he]
    exact funext fun t => funext (L_add hp ha hb t)
  have h1 (t : ℝ) :
      (∫ y, h t y * (ℒ t y + ℳ t y) ∂volumeOf (ρ t)) =
      (∫ y, h t y * ℒ t y ∂volumeOf (ρ t)) + ∫ y, h t y * ℳ t y ∂volumeOf (ρ t) := by
    simp_rw [mul_add]
    have hh := slice_continuous (h:=h) hf t
    exact integral_add (volume_integrable (hp.positive t)
      (hh.mul (slice_continuous (h:=ℒ) hL t)))
      (volume_integrable (hp.positive t) (hh.mul (slice_continuous (h:=ℳ) hM t)))
  have h2 (t : ℝ) :
      (∫ y, h t y * (η y + ξ y) ∂volumeOf (ρ t)) =
      (∫ y, h t y * η y ∂volumeOf (ρ t)) + ∫ y, h t y * ξ y ∂volumeOf (ρ t) := by
    simp_rw [mul_add]
    have hh := slice_continuous (h:=h) hf t
    exact integral_add (volume_integrable (hp.positive t) (hh.mul hs.1))
      (volume_integrable (hp.positive t) (hh.mul hw.1))
  have h₃ := (path_integral_continuous (h:=fun t y => h t y * ℒ t y) hp
    (hf.mul hL)).intervalIntegrable (μ:=volume) 0 1
  have h₄ := (path_integral_continuous (h:=fun t y => h t y * ℳ t y) hp
    (hf.mul hM)).intervalIntegrable (μ:=volume) 0 1
  unfold flux
  rw [he']
  simp_rw [h1,h2]
  rw [intervalIntegral.integral_add h₃ h₄]
  ring

theorem flux_partition {ι : Type} [Fintype ι] {w : ι → Y → ℝ}
    (hp : PotentialPath Ω ρ U) (ht : TimeTest χ)
    (hw : ∀ i, SmoothPotential (n:=n) (w i)) (hs : ∀ y, ∑ i, w i y = 1)
    (hf : Continuous (fun p : ℝ × Y => h p.1 p.2)) :
    (∑ i, flux ρ U χ (w i) h) =
    (∫ t in (0:ℝ)..1, deriv (deriv χ) t * ∫ y, h t y ∂volumeOf (ρ t)) +
    deriv χ 0 * (∫ y, h 0 y ∂volumeOf (ρ 0)) -
    deriv χ 1 * (∫ y, h 1 y ∂volumeOf (ρ 1)) := by
  classical
  have smooth (s : Finset ι) : SmoothPotential (n:=n) (fun y => ∑ i ∈ s, w i y) :=
    ⟨continuous_finsetSum _ fun i _ => (hw i).1,
      fun c => ContDiffOn.sum fun i _ => (hw i).2 c⟩
  have hz : flux ρ U χ (fun _ => 0) h = 0 := by
    have h0 : SmoothPotential (n:=n) (fun _ : Y => (0:ℝ)) :=
      ⟨continuous_const,fun _ => contDiffOn_const⟩
    have h' := flux_add_test hp ht h0 h0 hf
    simp only [zero_add] at h'
    linarith only [h']
  have hh (s : Finset ι) :
      (∑ i ∈ s, flux ρ U χ (w i) h) = flux ρ U χ (fun y => ∑ i ∈ s, w i y) h := by
    induction s using Finset.induction_on with
    | empty => simp [hz]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha,ih]
      exact (flux_add_test hp ht (hw a) (smooth s) hf).symm
  rw [hh Finset.univ,show (fun y => ∑ i, w i y) = fun _ => 1 from funext hs]
  have he (t : ℝ) :
      (∫ y, h t y * L ρ U (tensorTest χ (fun _ => 1)) t y ∂volumeOf (ρ t)) =
      deriv (deriv χ) t * ∫ y, h t y ∂volumeOf (ρ t) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    have hχ : tensorTest χ (fun _ : Y => 1) = fun s _ => χ s :=
      funext fun s => funext fun _ => mul_one _
    rw [hχ,L_only_time hp]
    exact mul_comm _ _
  unfold flux
  simp_rw [he,mul_one]

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
