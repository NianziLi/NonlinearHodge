import ComplexFiberBundle.Geometry.Mabuchi.BBGreenData
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open IntegralTransport PotentialConnection Orbit Delta

namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω A : Forms n Y} {ρ : ℝ → Forms n Y} {U f h b : ℝ → Y → ℝ}

open private gradPair metricSymmetric from
  ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeLieDerivative

variable {u v w c : Y → ℝ}

theorem gradient_symm (hA : Kahler A) (u w : Y → ℝ) (y : Y) :
    gradientAction A u w y = gradientAction A w u y := by
  let p := selectedChart n y
  let x := reader p y
  have hx : x ∈ p.dom := (readSpec p (selected_mem _)).1
  have hp := (hA.1 p).2.2 x hx
  let X := field A u p x
  let W := field A w p x
  change fderiv ℝ (w ∘ p.param) x X = fderiv ℝ (u ∘ p.param) x W
  exact (DFunLike.congr_fun (gradPair (A p) (w ∘ p.param) hp.2.2.1) X).symm.trans
    ((metricSymmetric hp.1 hp.2.1 W X).trans
      (DFunLike.congr_fun (gradPair (A p) (u ∘ p.param) hp.2.2.1) W))

variable [CompactSpace Y] [T2Space Y]

private theorem grad_cont (hA : Kahler A) (hu : SmoothPotential (n := n) u)
    (hw : SmoothPotential (n := n) w) : Continuous (gradientAction A u w) :=
  (smoothSlice (smooth_gradient (fun _ => hA) (Aubin.regular_const hA)
    (Aubin.along_const hu) (Aubin.along_const hw)) (t := 0) univ_mem).1

private theorem grad_mul (hA : Kahler A) (hu : SmoothPotential (n := n) u)
    (hc : SmoothPotential (n := n) c) (w : Y → ℝ) (y : Y) :
    gradientAction A (fun z => u z * c z) w y =
      u y * gradientAction A c w y + c y * gradientAction A u w y := by
  rw [gradient_symm hA,gradient_symm hA c w,gradient_symm hA u w,
    mul_comm (c y)]
  exact Spatial.read_mul (field A w) hu hc y

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
private theorem prod_smooth (hu : SmoothPotential (n := n) u)
    (hw : SmoothPotential (n := n) w) : SmoothPotential (n := n) (fun z => u z * w z) :=
  ⟨hu.1.mul hw.1,fun p => (hu.2 p).mul (hw.2 p)⟩

theorem volume_integrable (hA : Kahler A) (hu : Continuous u) :
    Integrable u (volumeOf A) := by
  let _ := Orbit.volume_finite hA
  exact hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def spatialPart (A : Forms n Y) (v c w : Y → ℝ) (y : Y) :=
  Z A v (Z A v w) y + (1/2:ℝ) * gradientAction A c w y + c y * lap A w y

theorem spatial_continuous (hA : Kahler A) (hv : SmoothPotential (n := n) v)
    (hc : SmoothPotential (n := n) c) (hw : SmoothPotential (n := n) w) :
    Continuous (spatialPart A v c w) :=
  ((Z_smooth hA hv (Z_smooth hA hv hw)).1.add
    (continuous_const.mul (grad_cont hA hc hw))).add (hc.1.mul (lap_continuous hA hw))

/-- Weighted Green formula in the spatial variables. No sign condition
on the acceleration c is needed. -/
theorem spatial_green (hA : Kahler A) (hv : SmoothPotential (n := n) v)
    (hc : SmoothPotential (n := n) c) (hu : SmoothPotential (n := n) u)
    (hw : SmoothPotential (n := n) w) :
    (∫ y, u y * spatialPart A v c w y ∂volumeOf A) =
      ∫ y, -(Z A v u y * Z A v w y) - (1/2:ℝ) * c y * gradientAction A u w y
        ∂volumeOf A := by
  let F := fun y => -(Z A v u y * Z A v w y) - (1/2:ℝ) * c y * gradientAction A u w y
  let P := Z A v (fun y => u y * Z A v w y)
  let Q := fun y => u y * c y * lap A w y
  let R := fun y => -(1/2:ℝ) * gradientAction A (fun z => u z * c z) w y
  have hz := Z_smooth hA hv hw
  have hm := prod_smooth hu hc
  have hp := prod_smooth hu hz
  have hf : Integrable F (volumeOf A) := volume_integrable hA
    (((Z_smooth hA hv hu).1.mul hz.1).neg.sub
      ((continuous_const.mul hc.1).mul (grad_cont hA hu hw)))
  have hP : Integrable P (volumeOf A) := volume_integrable hA (Z_smooth hA hv hp).1
  have hQ : Integrable Q (volumeOf A) := volume_integrable hA
    (hm.1.mul (lap_continuous hA hw))
  have hR : Integrable R (volumeOf A) := volume_integrable hA
    (continuous_const.mul (grad_cont hA hm hw))
  have h₁ : (∫ y, P y ∂volumeOf A) = 0 := integral_Z_zero hA hv hp
  have h₂ : (∫ y, Q y ∂volumeOf A) = ∫ y, R y ∂volumeOf A := lap_green hA hw hm
  have he (y : Y) : u y * spatialPart A v c w y = F y + P y + Q y - R y := by
    unfold spatialPart F P Q R
    rw [Z_mul hu hz,grad_mul hA hu hc]
    ring
  simp_rw [he]
  have h₃ : Integrable (fun y => F y + P y) (volumeOf A) := hf.add hP
  have h₄ : Integrable (fun y => F y + P y + Q y) (volumeOf A) := h₃.add hQ
  rw [integral_sub h₄ hR,integral_add h₃ hQ,
    integral_add hf hP,h₁,h₂,add_zero,add_sub_cancel_right]

theorem spatial_symm (hA : Kahler A) (hv : SmoothPotential (n := n) v)
    (hc : SmoothPotential (n := n) c) (hu : SmoothPotential (n := n) u)
    (hw : SmoothPotential (n := n) w) :
    (∫ y, u y * spatialPart A v c w y ∂volumeOf A) =
      ∫ y, w y * spatialPart A v c u y ∂volumeOf A := by
  rw [spatial_green hA hv hc hu hw,spatial_green hA hv hc hw hu]
  apply integral_congr_ae
  filter_upwards with y
  rw [gradient_symm hA u w,mul_comm (Z A v u y)]

theorem spatial_integral (hA : Kahler A) (hv : SmoothPotential (n := n) v)
    (hc : SmoothPotential (n := n) c) (hw : SmoothPotential (n := n) w) :
    (∫ y, spatialPart A v c w y ∂volumeOf A) = 0 := by
  have h1 : SmoothPotential (n := n) (fun _ : Y => (1:ℝ)) :=
    ⟨continuous_const,fun _ => contDiffOn_const⟩
  have he := spatial_green hA hv hc h1 hw
  have hZ (y : Y) : Z A v (fun _ => 1) y = 0 := by
    simp [Z,Function.comp_def]
  have hG (y : Y) : gradientAction A (fun _ => 1) w y = 0 := by
    rw [gradient_symm hA]
    simp [gradientAction,Function.comp_def]
  simpa only [hZ,hG,one_mul,zero_mul,mul_zero,neg_zero,sub_zero,integral_zero] using he

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
