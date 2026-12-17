import ComplexFiberBundle.Geometry.Mabuchi.PotentialScalarVariation
import ComplexFiberBundle.Geometry.Mabuchi.LichnerowiczIntegration
import ComplexFiberBundle.Geometry.Mabuchi.GlobalScalarCurvature
import ComplexFiberBundle.Geometry.Mabuchi.PotentialVolume

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω : Forms n Y} {u : Y → ℝ}

private theorem wdiv_scale (A : Coord n → Bilinear n) (W : Coord n → Coord n) (a : ℝ) :
    wdiv A (a • W) = a • wdiv A W := by
  funext x
  simp only [Pi.smul_apply,wdiv,fderiv_const_smul_field,← trCLM_apply,map_smul,
    smul_eq_mul,mul_add]

private theorem covector_scale (A : Coord n → Bilinear n) (W : Coord n → Coord n) (a : ℝ) :
    variationCovector A (a • W) = a • variationCovector A W := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  simp only [variationCovector,wdiv_scale,Pi.smul_apply,sub_apply,dc_apply,
    fderiv_const_smul_field,map_smul,smul_apply,smul_eq_mul]
  ring

private theorem exterior_scale (A : Coord n → Bilinear n) (W : Coord n → Coord n)
    (a : ℝ) (x : Coord n) :
    traceA (A x) (localExterior (variationCovector A (a • W)) x) =
      a * traceA (A x) (localExterior (variationCovector A W) x) := by
  rw [covector_scale,traceA,traceA,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  have he : fderiv ℝ (a • variationCovector A W) = a • fderiv ℝ (variationCovector A W) :=
    fderiv_const_smul_field (𝕜 := ℝ) (f := variationCovector A W) a
  simp only [localExterior,altJet_apply,he,Pi.smul_apply,smul_apply,smul_eq_mul]
  ring

private theorem exterior_congr (A : Coord n → Bilinear n) {V W : Coord n → Coord n}
    {x : Coord n} (h : V =ᶠ[𝓝 x] W) :
    localExterior (variationCovector A V) x = localExterior (variationCovector A W) x := by
  have he : wdiv A V =ᶠ[𝓝 x] wdiv A W := by
    filter_upwards [h,h.fderiv (𝕜 := ℝ)] with z hz hd
    rw [wdiv,wdiv,hz,hd]
  have hh : variationCovector A V =ᶠ[𝓝 x] variationCovector A W := by
    filter_upwards [h,he.fderiv (𝕜 := ℝ)] with z hz hd
    rw [variationCovector,variationCovector,dc,dc,hz,hd]
  rw [localExterior,localExterior,hh.fderiv_eq]

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
/-- The volume-transport gradient is the same metric gradient as the
one used to define the Lichnerowicz pairing. -/
theorem RealGradient.field_eq (hΩ : Kahler Ω) (G : RealGradient Ω u)
    (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) : field Ω u c x = G.W c x := by
  by_contra h
  have hp := (good_in_chart hΩ c hx).2 _ (sub_ne_zero.mpr h)
  rw [map_sub,sub_apply,scalar_field_gradient hΩ u c x hx,G.grad c x hx,sub_self] at hp
  exact lt_irrefl _ hp

private theorem trace_field_op (hΩ : Kahler Ω) (G : RealGradient Ω u)
    (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
    traceA (Ω c x) (localExterior (variationCovector (Ω c) (field Ω u c)) x) =
      G.op (c.param x) := by
  have h : field Ω u c =ᶠ[𝓝 x] G.W c :=
    (c.openDom.eventually_mem hx).mono (G.field_eq hΩ c)
  obtain ⟨_,_,_,he⟩ := G.op_field hΩ
  rw [exterior_congr _ h,(he c x hx).2.2]

variable [CompactSpace Y] [T2Space Y] {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

/-- Variation of the global Kähler scalar along a potential path.
The operator here is normalized for a perturbation by twice ddᶜ. -/
theorem global_scalar_variation (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (t : ℝ) (G : RealGradient (ρ t) (timePotential U t)) (y : Y) :
    HasDerivAt (fun s => globalScalar (ρ s) y)
      ((1/2:ℝ) * gradientAction (ρ t) (timePotential U t) (globalScalar (ρ t)) y -
        (1/2:ℝ) * G.op y) t := by
  let c := selectedChart n y
  let z := reader c y
  have hy : y ∈ chartSet c := selected_mem y
  have hz : z ∈ c.dom := (readSpec c hy).1
  have heq : c.param z = y := (readSpec c hy).2.1
  have hg : globalScalar (ρ t) ∘ c.param =ᶠ[𝓝 z] scalar (ρ t c) :=
    (c.openDom.eventually_mem hz).mono fun x hx => globalScalar_in_chart (hρ t) c hx
  have hd := scalar_variation_potential hΩ hU hρ hr he t c z hz
  rw [exterior_scale,trace_field_op (hρ t) G c z hz,heq,
    Pi.smul_apply,map_smul,smul_eq_mul,← hg.fderiv_eq] at hd
  exact hd

/-- Pairing the covariant scalar variation against any smooth test
yields the negative mixed Lichnerowicz form in the orbit volume. -/
theorem integrated_scalar_variation (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (t : ℝ) {f : Y → ℝ} (G : RealGradient (ρ t) (timePotential U t))
    (H : RealGradient (ρ t) f) :
    (∫ y, f y * (deriv (fun s => globalScalar (ρ s) y) t -
      (1/2:ℝ) * gradientAction (ρ t) (timePotential U t) (globalScalar (ρ t)) y)
      ∂volumeOf (ρ t)) = -(1/2:ℝ) * ∫ y, G.pairing H y ∂volumeOf (ρ t) := by
  rw [volumeOf_eq_dV (hρ t),dV_eq_kahlerVolume (hρ t),
    ← G.pairing_integral (hρ t) H,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [(global_scalar_variation hΩ hU hρ hr he t G y).deriv]
  ring

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
