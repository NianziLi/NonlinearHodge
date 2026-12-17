import ComplexFiberBundle.Geometry.Mabuchi.BBReferenceDensity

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
open Equivariant HolomorphicVariation Orbit Delta
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

omit [CompactSpace Y] [T2Space Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
private theorem curvature_smooth (hΩ : Kahler Ω) (c : Patch n Y)
    {p : ℝ × Coord n} (hp : p.2 ∈ c.dom)
    {v w : ℝ × Coord n → Coord n} (hv : ContDiffAt ℝ ∞ v p) (hw : ContDiffAt ℝ ∞ w p) :
    ContDiffAt ℝ ∞ (fun q => curv (logDens (Ω c)) q.2 (v q) (w q)) p := by
  have h := density_log_smooth hΩ c hp
  have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ (logDens (Ω c))) p.2 := h.fderiv_right (by simp)
  have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ (logDens (Ω c)))) p.2 :=
    h₁.fderiv_right (by simp)
  have h₃ := h₂.comp p contDiffAt_snd
  simp_rw [curv_apply]
  have hJ {u : ℝ × Coord n → Coord n} (hu : ContDiffAt ℝ ∞ u p) :
      ContDiffAt ℝ ∞ (fun q => Complex.I • u q) p :=
    (J n).contDiff.contDiffAt.comp p hu
  exact (((h₃.clm_apply hw).clm_apply (hJ hv)).sub
    ((h₃.clm_apply hv).clm_apply (hJ hw))).div_const 2

omit [CompactSpace Y] [T2Space Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
private theorem trace_smooth (hΩ : Kahler Ω)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ) (c : Patch n Y)
    {p : ℝ × Coord n} (hp : p ∈ univ ×ˢ c.dom) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Coord n =>
      traceA (ρ q.1 c q.2) (curv (logDens (Ω c)) q.2)) p := by
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (ρ p.1 c p.2) :=
    (local_invertible ((hρ p.1).1 c) hp.2).contDiffAt_map_inverse
  have hd := (hr c).contDiffAt ((isOpen_univ.prod c.openDom).mem_nhds hp)
  unfold traceA
  apply ContDiffAt.sum
  intro ij _
  apply ContDiffAt.mul
  · have ht := (hi.comp p hd).clm_apply (contDiffAt_const (c := delta ij.1))
    exact contDiffAt_const.mul ((delta ij.2).contDiff.contDiffAt.comp p ht)
  · apply curvature_smooth hΩ c hp.2 <;> exact contDiffAt_const

theorem reference_smooth (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (r : ℝ) : SmoothAlong (n := n) univ (reference Ω ρ U r) := by
  intro c
  apply ContDiffOn.congr (f := fun p : ℝ × Coord n => referenceIn Ω ρ U r p.1 c p.2)
  · intro p hp
    have ha := (smooth_D hU hρ hr (smooth_time hU) c).contDiffAt
      ((isOpen_univ.prod c.openDom).mem_nhds hp)
    have hw := smooth_W_chart hU hρ hr p.1 c p.2 hp.2
    have hz := smooth_Z_chart hU hρ hr p.1 c p.2 hp.2
    have hq := curvature_smooth hΩ c (p := p) hp.2 hw hz
    exact (((contDiffAt_const (c := r)).mul ha).add
      ((contDiffAt_const (c := (2:ℝ))).mul hq) |>.add
      (ha.mul (trace_smooth hΩ hρ hr c hp))).contDiffWithinAt
  · exact fun p hp => reference_chart hΩ hU hρ hr he r p.1 c p.2 hp.2

theorem reference_integral (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (r t : ℝ) (G : RealGradient (ρ t) (timePotential U t)) :
    (∫ y, reference Ω ρ U r t y ∂volumeOf (ρ t)) =
      ((∫ y, (r - globalScalar (ρ t) y) * acceleration ρ U t y ∂volumeOf (ρ t)) +
        (1/2:ℝ) * (∫ y, G.pairing G y ∂volumeOf (ρ t))) -
      ∫ y, L ρ U (logRatio Ω ρ) t y ∂volumeOf (ρ t) := by
  let f := fun y => (r - globalScalar (ρ t) y) * acceleration ρ U t y
  let p := fun y => (1/2:ℝ) * G.pairing G y
  let q := lap (ρ t) (acceleration ρ U t)
  have ha := smoothSlice (smooth_D hU hρ hr (smooth_time hU)) (t:=t) univ_mem
  have hf : Continuous f := (continuous_const.sub (globalScalar_continuous (hρ t))).mul ha.1
  have hp : Continuous p := continuous_const.mul (G.pairing_continuous (hρ t) G)
  have hq : Continuous q := lap_continuous (hρ t) ha
  have hs := (smoothSlice (reference_smooth hΩ hU hρ hr he r) (t:=t) univ_mem).1
  have hL : Continuous (L ρ U (logRatio Ω ρ) t) := by
    apply (((hf.add hp).add hq).sub hs).congr
    intro y
    change f y + p y + q y - reference Ω ρ U r t y = _
    rw [reference_eq hΩ hU hρ hr he r t G y]
    exact sub_sub_cancel _ _
  have hi : Integrable (fun y => f y + p y + q y) (volumeOf (ρ t)) :=
    KEnergy.integrable_volume (hρ t) ((hf.add hp).add hq)
  have hj : Integrable (fun y => f y + p y) (volumeOf (ρ t)) :=
    KEnergy.integrable_volume (hρ t) (hf.add hp)
  have hk := KEnergy.integrable_volume (hρ t) hL
  have hm := KEnergy.integrable_volume (hρ t) hq
  have hn := KEnergy.integrable_volume (hρ t) hf
  have ho := KEnergy.integrable_volume (hρ t) hp
  simp_rw [reference_eq hΩ hU hρ hr he r t G]
  rw [integral_sub hi hk,integral_add hj hm,integral_add hn ho]
  unfold p q
  rw [lap_integral (hρ t) ha,add_zero,integral_const_mul]

theorem reference_integral_continuous (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (r : ℝ) : Continuous (fun t => ∫ y, reference Ω ρ U r t y ∂volumeOf (ρ t)) := by
  exact continuous_iff_continuousAt.mpr fun t =>
    (integral_deriv hΩ hU hρ hr he (reference_smooth hΩ hU hρ hr he r) t).continuousAt

theorem b_smooth (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ) (r : ℝ) :
    ContDiff ℝ ∞ (b Ω ρ U r) := by
  have hs : SmoothAlong (n := n) univ (fun t => KEnergy.ricciTrace Ω (ρ t)) := by
    intro c
    apply ContDiffOn.congr (f := fun q : ℝ × Coord n =>
      -traceA (ρ q.1 c q.2) (curv (logDens (Ω c)) q.2))
    · exact fun _ hp => (trace_smooth hΩ hρ hr c hp).neg.contDiffWithinAt
    · exact fun q hq => KEnergy.ricci_in_chart hΩ (hρ q.1) c hq.2
  let f := fun t y => (r - KEnergy.ricciTrace Ω (ρ t) y) * timePotential U t y
  have hf : SmoothAlong (n := n) univ f :=
    fun c => (contDiffOn_const.sub (hs c)).mul (smooth_time hU c)
  have h := KEnergy.test_smooth hΩ (F := ρ) hr (fun t => (hρ t).2) (f := f) hf
  have he : b Ω ρ U r = fun t => KEnergy.test Ω (ρ t) (f t) := by
    funext t
    rw [b_eq hΩ hU hρ hr,KEnergy.test_eq hΩ (hρ t) (smoothSlice hf (t:=t) univ_mem).1]
  rw [he]
  exact h

theorem b_continuous (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ) (r : ℝ) :
    Continuous (b Ω ρ U r) := (b_smooth hΩ hU hρ hr r).continuous

end ComplexFiberBundle.Geometry.Mabuchi.BB
end