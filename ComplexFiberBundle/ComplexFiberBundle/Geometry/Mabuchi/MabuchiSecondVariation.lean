import ComplexFiberBundle.Geometry.Mabuchi.DeltaIntegral
import ComplexFiberBundle.Geometry.Mabuchi.JointScalarCurvature
import ComplexFiberBundle.Geometry.Mabuchi.IntegratedScalarVariation

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open MongeAmpere Aubin NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.Mabuchi.KEnergy

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω A R : Forms n Y} {u v : Y → ℝ}

variable {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

variable {f g : ℝ → Y → ℝ}

omit [CompactSpace Y] [T2Space Y] in
theorem scalar_smooth (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ) :
    SmoothAlong (n := n) univ (fun t => globalScalar (ρ t)) := by
  intro c
  apply ContDiffOn.congr (f := fun p : ℝ × Coord n => scalar (ρ p.1 c) p.2)
  · intro p hp
    exact (scalar_joint (η := fun t => ρ t c) ((hρ p.1).1 c) hp.2
      ((hr c).contDiffAt ((isOpen_univ.prod c.openDom).mem_nhds hp))).contDiffWithinAt
  · exact fun p hp => globalScalar_in_chart (hρ p.1) c hp.2

omit [CompactSpace Y] [T2Space Y] in
private lemma field_product (hu : SmoothPotential (n := n) u)
    (hv : SmoothPotential (n := n) v) (k : ℝ) (w : Y → ℝ) (y : Y) :
    gradientAction A w (fun x => (k - u x) * v x) y =
      (k - u y) * gradientAction A w v y - v y * gradientAction A w u y := by
  let c := selectedChart n y
  let z := reader c y
  obtain ⟨hz,he,_⟩ := readSpec c (show y ∈ chartSet c from selected_mem _)
  have hu' := ((hu.2 c).contDiffAt (c.openDom.mem_nhds hz)).differentiableAt (by simp)
  have hv' := ((hv.2 c).contDiffAt (c.openDom.mem_nhds hz)).differentiableAt (by simp)
  have h : HasFDerivAt (fun x => k - (u ∘ c.param) x) (-fderiv ℝ (u ∘ c.param) z) z := by
    have hd := (hasFDerivAt_const k z).sub hu'.hasFDerivAt
    rw [zero_sub] at hd
    exact hd
  let W := field A w c z
  change fderiv ℝ (fun x => (k - (u ∘ c.param) x) * (v ∘ c.param) x) z W =
    (k - u y) * fderiv ℝ (v ∘ c.param) z W - v y * fderiv ℝ (u ∘ c.param) z W
  rw [fderiv_fun_mul h.differentiableAt hv', h.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,neg_apply,Function.comp_apply]
  rw [show c.param z = y from he]
  ring

private lemma D_product (hf : SmoothAlong (n := n) univ f)
    (hg : SmoothAlong (n := n) univ g) (t k : ℝ) (y : Y) :
    Delta.D ρ U (fun r x => (k - g r x) * f r x) t y =
      (k - g t y) * Delta.D ρ U f t y - f t y * Delta.D ρ U g t y := by
  have h : HasDerivAt (fun r => k - g r y) (-timePotential g t y) t := by
    have hd := (hasDerivAt_const t k).sub (timeAt hg (t := t) univ_mem y)
    rw [zero_sub] at hd
    exact hd
  have h' : timePotential (fun r x => (k - g r x) * f r x) t y =
      -timePotential g t y * f t y + (k - g t y) * timePotential f t y :=
    (h.mul (timeAt hf univ_mem y)).deriv
  unfold Delta.D
  rw [h',field_product (smoothSlice hg univ_mem) (smoothSlice hf univ_mem)]
  ring

/-- Differentiating the scalar curvature one-form in the direction of
an arbitrary path of smooth potentials with any smooth test field. -/
theorem second_deriv (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (hf : SmoothAlong (n := n) univ f) (t k : ℝ)
    (G : RealGradient (ρ t) (timePotential U t)) (H : RealGradient (ρ t) (f t)) :
    HasDerivAt (fun s => ∫ y, (k - globalScalar (ρ s) y) * f s y ∂volumeOf (ρ s))
      ((∫ y, (k - globalScalar (ρ t) y) * Delta.D ρ U f t y ∂volumeOf (ρ t)) +
        (1/2:ℝ) * ∫ y, G.pairing H y ∂volumeOf (ρ t)) t := by
  let g := fun s => globalScalar (ρ s)
  have hg : SmoothAlong (n := n) univ g := scalar_smooth hρ hr
  have hw : SmoothAlong (n := n) univ (fun s y => (k - g s y) * f s y) :=
    fun c => (contDiffOn_const.sub (hg c)).mul (hf c)
  have h₁ : Continuous (fun y => (k - g t y) * Delta.D ρ U f t y) :=
    (continuous_const.sub (smoothSlice hg (t := t) univ_mem).1).mul
      (smoothSlice (Delta.smooth_D hU hρ hr hf) (t := t) univ_mem).1
  have h₂ : Continuous (fun y => f t y * Delta.D ρ U g t y) :=
    (smoothSlice hf (t := t) univ_mem).1.mul
      (smoothSlice (Delta.smooth_D hU hρ hr hg) (t := t) univ_mem).1
  have hi : (∫ y, f t y * Delta.D ρ U g t y ∂volumeOf (ρ t)) =
      -(1/2:ℝ) * ∫ y, G.pairing H y ∂volumeOf (ρ t) :=
    integrated_scalar_variation hΩ hU hρ hr he t G H
  apply (Delta.integral_deriv hΩ hU hρ hr he hw t).congr_deriv
  simp_rw [D_product hf hg]
  let _ := Orbit.volume_finite (hρ t)
  rw [integral_sub (h₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (h₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    hi,neg_mul,sub_neg_eq_add]

end ComplexFiberBundle.Geometry.Mabuchi.KEnergy
end
