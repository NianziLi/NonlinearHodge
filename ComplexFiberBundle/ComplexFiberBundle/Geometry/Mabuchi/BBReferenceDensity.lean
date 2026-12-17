import ComplexFiberBundle.Geometry.Mabuchi.DeltaBochnerBound
import ComplexFiberBundle.Geometry.Mabuchi.MabuchiFirstVariation
import ComplexFiberBundle.Geometry.Mabuchi.MabuchiSecondVariation
import ComplexFiberBundle.Geometry.Mabuchi.BBGreenData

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

/-- The part of the Mabuchi slope coming from the reference metric. -/
def b (Ω : Forms n Y) (ρ : ℝ → Forms n Y) (U : ℝ → Y → ℝ) (r t : ℝ) : ℝ :=
  ∫ y, (r - globalScalar (ρ t) y - lap (ρ t) (logRatio Ω ρ t) y) *
    timePotential U t y ∂volumeOf (ρ t)

/-- The reference density in one chart. -/
def referenceIn (Ω : Forms n Y) (ρ : ℝ → Forms n Y) (U : ℝ → Y → ℝ)
    (r t : ℝ) (c : Patch n Y) (x : Coord n) :=
  let w := movingW ρ U c t x
  let a := acceleration ρ U t (c.param x)
  r * a + 2 * curv (logDens (Ω c)) x w (J n w) +
    a * traceA (ρ t c x) (curv (logDens (Ω c)) x)

def reference (Ω : Forms n Y) (ρ : ℝ → Forms n Y) (U : ℝ → Y → ℝ)
    (r t : ℝ) (y : Y) :=
  let c := selectedChart n y
  referenceIn Ω ρ U r t c (reader c y)

theorem lap_logRatio (hΩ : Kahler Ω) (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (t : ℝ) (y : Y) :
    lap (ρ t) (logRatio Ω ρ t) y =
      KEnergy.ricciTrace Ω (ρ t) y - globalScalar (ρ t) y := by
  obtain ⟨c,x,hx,rfl⟩ := patch_cover (n:=n) y
  have hf := smoothSlice (smooth_logRatio hΩ hρ hr) (t:=t) univ_mem
  rw [lap_chart (hρ t) hf c hx,KEnergy.ricci_in_chart hΩ (hρ t) c hx,
    globalScalar_in_chart (hρ t) c hx,scalar]
  unfold logRatio
  rw [curv_logRatio hΩ (hρ t) c hx,KEnergy.trace_apply_sub]
  ring

theorem b_eq (hΩ : Kahler Ω) (_hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ) (r t : ℝ) :
    b Ω ρ U r t = ∫ y, (r - KEnergy.ricciTrace Ω (ρ t) y) *
      timePotential U t y ∂volumeOf (ρ t) := by
  unfold b
  apply integral_congr_ae
  filter_upwards with y
  rw [lap_logRatio hΩ hρ hr]
  ring

theorem b_split (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (r t : ℝ) :
    b Ω ρ U r t =
      (∫ y, (r - globalScalar (ρ t) y) * timePotential U t y ∂volumeOf (ρ t)) -
        ∫ y, D ρ U (logRatio Ω ρ) t y ∂volumeOf (ρ t) := by
  have hf := smooth_logRatio hΩ hρ hr
  have hd := (integral_deriv hΩ hU hρ hr he hf t).unique
    (KEnergy.entropy_deriv hΩ hU hρ hr he t)
  have hv := (smoothTime hU (t := t) univ_mem).1
  have hs := globalScalar_continuous (hρ t)
  have hi : Integrable (fun y => (r - globalScalar (ρ t) y) * timePotential U t y)
      (volumeOf (ρ t)) :=
    KEnergy.integrable_volume (hρ t) ((continuous_const.sub hs).mul hv)
  have hj : Integrable (fun y => (KEnergy.ricciTrace Ω (ρ t) y - globalScalar (ρ t) y) *
      timePotential U t y) (volumeOf (ρ t)) :=
    KEnergy.integrable_volume (hρ t) (((KEnergy.ricci_continuous hΩ (hρ t)).sub hs).mul hv)
  rw [b_eq hΩ hU hρ hr,hd,← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards with y
  ring

private theorem reference_local (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (r t : ℝ) (G : RealGradient (ρ t) (timePotential U t))
    (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
    referenceIn Ω ρ U r t c x =
      ((r - globalScalar (ρ t) (c.param x)) * acceleration ρ U t (c.param x) +
        (1/2:ℝ) * G.pairing G (c.param x) + lap (ρ t) (acceleration ρ U t) (c.param x)) -
        L ρ U (logRatio Ω ρ) t (c.param x) := by
  have hL (y : Y) : L ρ U (logRatio Ω ρ) t y =
      horizontal ρ U (logRatio Ω ρ) t y +
      acceleration ρ U t y * lap (ρ t) (logRatio Ω ρ t) y := rfl
  have ha := smoothSlice (smooth_D hU hρ hr (smooth_time hU)) (t:=t) univ_mem
  rw [hL,horizontal_logRatio hΩ hU hρ hr he t G c x hx,
    lap_logRatio hΩ hρ hr,KEnergy.ricci_in_chart hΩ (hρ t) c hx,lap_chart (hρ t) ha c hx]
  unfold referenceIn
  dsimp only
  ring

theorem reference_eq (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (r t : ℝ) (G : RealGradient (ρ t) (timePotential U t)) (y : Y) :
    reference Ω ρ U r t y = ((r - globalScalar (ρ t) y) * acceleration ρ U t y +
      (1/2:ℝ) * G.pairing G y + lap (ρ t) (acceleration ρ U t) y) -
      L ρ U (logRatio Ω ρ) t y := by
  let c := selectedChart n y
  obtain ⟨hx,heq,_⟩ := readSpec c (show y ∈ chartSet c from selected_mem _)
  have h := reference_local hΩ hU hρ hr he r t G c _ hx
  rw [heq] at h
  exact h

theorem reference_chart (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (r t : ℝ) (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
    reference Ω ρ U r t (c.param x) = referenceIn Ω ρ U r t c x := by
  obtain ⟨G⟩ := RealGradient.exists_grad (hρ t) (smoothTime hU (t:=t) univ_mem)
  exact (reference_eq hΩ hU hρ hr he r t G _).trans (reference_local hΩ hU hρ hr he r t G c x hx).symm

end ComplexFiberBundle.Geometry.Mabuchi.BB
end