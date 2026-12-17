import ComplexFiberBundle.Geometry.Mabuchi.BBSpatialGreen
import ComplexFiberBundle.Geometry.Mabuchi.BBTimeMultiplier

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

theorem L_split (ρ : ℝ → Forms n Y) (U f : ℝ → Y → ℝ) (t : ℝ) (y : Y) :
    L ρ U f t y = D ρ U (D ρ U f) t y +
      spatialPart (ρ t) (timePotential U t) (D ρ U (timePotential U) t) (f t) y := by
  simp only [L,spatialPart,add_assoc]

variable [CompactSpace Y] [T2Space Y]

theorem L_continuous (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t))
    (hr : Aubin.Regular ρ) (hf : SmoothAlong (n := n) univ f) (t : ℝ) :
    Continuous (L ρ U f t) := by
  rw [show L ρ U f t = _ from funext (L_split ρ U f t)]
  exact (smoothSlice (smooth_D hU hρ hr (smooth_D hU hρ hr hf)) (t := t) univ_mem).1.add
    (spatial_continuous (hρ t) (smoothTime hU univ_mem)
      (smoothSlice (smooth_D hU hρ hr (smooth_time hU)) univ_mem)
      (smoothSlice hf univ_mem))

/-- Only the second material derivative survives integration over a fiber. -/
theorem integral_L (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t))
    (hr : Aubin.Regular ρ) (hf : SmoothAlong (n := n) univ f) (t : ℝ) :
    (∫ y, L ρ U f t y ∂volumeOf (ρ t)) =
      ∫ y, D ρ U (D ρ U f) t y ∂volumeOf (ρ t) := by
  have hv := smoothTime hU (t := t) univ_mem
  have hc := smoothSlice (smooth_D hU hρ hr (smooth_time hU)) (t := t) univ_mem
  have hw := smoothSlice hf (t := t) univ_mem
  have hd := smoothSlice (smooth_D hU hρ hr (smooth_D hU hρ hr hf)) (t := t) univ_mem
  simp_rw [L_split]
  rw [integral_add (volume_integrable (hρ t) hd.1)
    (volume_integrable (hρ t) (spatial_continuous (hρ t) hv hc hw)),
    spatial_integral (hρ t) hv hc hw,add_zero]

theorem D_sub (hh : SmoothAlong (n := n) univ h) (hb : SmoothAlong (n := n) univ b)
    (t : ℝ) (y : Y) :
    D ρ U (fun s z => h s z - b s z) t y = D ρ U h t y - D ρ U b t y := by
  have hn : SmoothAlong (n := n) univ (fun s z => (-1:ℝ) * b s z) :=
    fun c => contDiffOn_const.mul (hb c)
  have he := D_add (ρ := ρ) (U := U) hh hn t y
  rw [D_const_mul hb] at he
  simpa only [neg_one_mul,sub_eq_add_neg] using he

/-- Green identity for the evolving Kähler volume. -/
theorem green_time (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (p : Patch n Y) z, z ∈ p.dom → ∀ a b,
      ρ t p z a b = Ω p z a b + ddc (U t) p z a b)
    (hh : SmoothAlong (n := n) univ h) (hb : SmoothAlong (n := n) univ b) (t : ℝ) :
    HasDerivAt (fun s => ∫ y, h s y * D ρ U b s y - b s y * D ρ U h s y ∂volumeOf (ρ s))
      (∫ y, h t y * L ρ U b t y - b t y * L ρ U h t y ∂volumeOf (ρ t)) t := by
  have hDh := smooth_D hU hρ hr hh
  have hDb := smooth_D hU hρ hr hb
  have h₁ : SmoothAlong (n := n) univ (fun s y => h s y * D ρ U b s y) :=
    fun p => (hh p).mul (hDb p)
  have h₂ : SmoothAlong (n := n) univ (fun s y => b s y * D ρ U h s y) :=
    fun p => (hb p).mul (hDh p)
  let W := fun s y => h s y * D ρ U b s y - b s y * D ρ U h s y
  have hW : SmoothAlong (n := n) univ W := fun p => (h₁ p).sub (h₂ p)
  apply (integral_deriv hΩ hU hρ hr he hW t).congr_deriv
  let v := timePotential U t
  let c := D ρ U (timePotential U) t
  let P := fun y => h t y * spatialPart (ρ t) v c (b t) y
  let Q := fun y => b t y * spatialPart (ρ t) v c (h t) y
  have hv := smoothTime hU (t := t) univ_mem
  have hc := smoothSlice (smooth_D hU hρ hr (smooth_time hU)) (t := t) univ_mem
  have hu := smoothSlice hh (t := t) univ_mem
  have hw := smoothSlice hb (t := t) univ_mem
  have hP : Integrable P (volumeOf (ρ t)) :=
    volume_integrable (hρ t) (hu.1.mul (spatial_continuous (hρ t) hv hc hw))
  have hQ : Integrable Q (volumeOf (ρ t)) :=
    volume_integrable (hρ t) (hw.1.mul (spatial_continuous (hρ t) hv hc hu))
  have hPQ : (∫ y, P y ∂volumeOf (ρ t)) = ∫ y, Q y ∂volumeOf (ρ t) :=
    spatial_symm (hρ t) hv hc hu hw
  have hi := volume_integrable (hρ t)
    (smoothSlice (smooth_D hU hρ hr hW) (t := t) univ_mem).1
  have hi' : Integrable (fun y => P y - Q y) (volumeOf (ρ t)) := hP.sub hQ
  have hp (y : Y) : h t y * L ρ U b t y - b t y * L ρ U h t y =
      D ρ U W t y + (P y - Q y) := by
    unfold W P Q v c
    rw [D_sub h₁ h₂,D_mul hh hDb,D_mul hb hDh,L_split,L_split]
    ring
  simp_rw [hp]
  rw [integral_add hi hi',integral_sub hP hQ,hPQ,sub_self,add_zero]

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
