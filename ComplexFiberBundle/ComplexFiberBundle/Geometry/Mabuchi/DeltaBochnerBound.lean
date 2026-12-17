import ComplexFiberBundle.Geometry.Mabuchi.DeltaTruncation
import ComplexFiberBundle.Geometry.Mabuchi.DeltaBracket
import ComplexFiberBundle.Geometry.Mabuchi.DeltaBochner
import ComplexFiberBundle.Geometry.Mabuchi.IntegratedScalarVariation
import ComplexFiberBundle.Geometry.Mabuchi.GradientPairingTrace
import ComplexFiberBundle.Geometry.Mabuchi.DeltaHorizontalHessian
import ComplexFiberBundle.Geometry.Mabuchi.DeltaLaplacian
import ComplexFiberBundle.Geometry.Mabuchi.LichnerowiczKernel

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
namespace ComplexFiberBundle.Geometry.Mabuchi.Delta

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

theorem horizontal_chart (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    {f : ℝ → Y → ℝ} (hf : SmoothAlong (n:=n) univ f) (t : ℝ)
    (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
    horizontal ρ U f t (c.param x) =
      localH (movingW ρ U c) (movingZ ρ U c) (fun s => f s ∘ c.param) t x := by
  have ha := smoothSlice (smooth_D hU hρ hr (smooth_time hU)) (t:=t) univ_mem
  rw [horizontal,DD_chart hρ hr hU hf c t hx,ZZ_chart hρ hU hf c t hx,
    gradient_chart (hρ t) ha (smoothSlice hf univ_mem) c hx,localH]
  congr 1
  have hb := flow_bracket hU hρ hr he t c x hx
  exact ((congrArg (fderiv ℝ (f t ∘ c.param) x) hb).trans
    (by rw [map_smul,smul_eq_mul])).symm

omit [CompactSpace Y] [T2Space Y] in
theorem moving_pairing {t : ℝ} (h : Kahler (ρ t))
    (G : RealGradient (ρ t) (timePotential U t))
    (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
    let A := fderiv ℝ (movingW ρ U c t) x
    let B := fderiv ℝ (movingZ ρ U c t) x
    rTrace (A.comp A) + rTrace (B.comp B) = (1/2:ℝ) * G.pairing G (c.param x) := by
  have hw : movingW ρ U c t =ᶠ[𝓝 x] fun z => (1/2:ℝ) • G.W c z := by
    filter_upwards [c.openDom.mem_nhds hx] with z hz
    exact congrArg (fun v => (1/2:ℝ) • v) (G.field_eq h c z hz)
  have hz : movingZ ρ U c t =ᶠ[𝓝 x] fun z => J n ((1/2:ℝ) • G.W c z) := by
    filter_upwards [hw] with z hzz using congrArg (J n) hzz
  dsimp only
  rw [hw.fderiv_eq,hz.fderiv_eq]
  exact G.pairing_trace h c x hx

theorem moving_density (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (t : ℝ) (G : RealGradient (ρ t) (timePotential U t))
    (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
    localH (movingW ρ U c) (movingZ ρ U c) (fun s => logDens (ρ s c)) t x =
      traceA (ρ t c x) (curv (acceleration ρ U t ∘ c.param) x) +
      (1/2:ℝ) * G.pairing G (c.param x) := by
  let W := movingW ρ U c
  let V := movingZ ρ U c
  let l := fun s => logDens (ρ s c)
  have hn : univ ×ˢ c.dom ∈ 𝓝 (t,x) := prod_mem_nhds univ_mem (c.openDom.mem_nhds hx)
  have hd : ∀ᶠ p in 𝓝 (t,x), locD W l p.1 p.2 = rTrace (fderiv ℝ (W p.1) p.2) := by
    filter_upwards [hn] with p hp
    have hh : deriv (fun s => l s p.2) p.1 =
        wdiv (ρ p.1 c) (W p.1) p.2 := (logDens_time hU hρ he p.1 c p.2 hp.2).deriv
    rw [locD,hh,wdiv]
    exact add_sub_cancel_right _ _
  have hz : ∀ᶠ p in 𝓝 (t,x), locZ V l p.1 p.2 = -rTrace (fderiv ℝ (V p.1) p.2) := by
    filter_upwards [hn] with p hp
    have hh : wdiv (ρ p.1 c) (V p.1) p.2 = 0 :=
      wdiv_Z_zero (hρ p.1) (smoothTime hU univ_mem) c hp.2
    unfold wdiv at hh
    change fderiv ℝ (l p.1) p.2 (V p.1 p.2) = _
    change rTrace (fderiv ℝ (V p.1) p.2) + fderiv ℝ (l p.1) p.2 (V p.1 p.2) = 0 at hh
    linarith
  have hb := local_bochner (W:=W) (Z:=V) (l:=l)
    (smooth_W_chart hU hρ hr t c x hx) (smooth_Z_chart hU hρ hr t c x hx) hd hz
  let B := fun y => deriv (fun s => W s y) t - fderiv ℝ (W t) y (W t y) -
    fderiv ℝ (V t) y (V t y)
  have heq : B =ᶠ[𝓝 x] fun y => (1/2:ℝ) • field (ρ t) (acceleration ρ U t) c y := by
    filter_upwards [c.openDom.mem_nhds hx] with y hy
    exact flow_bracket hU hρ hr he t c y hy
  have hh : wdiv (ρ t c) B x =
      traceA (ρ t c x) (curv (acceleration ρ U t ∘ c.param) x) := by
    rw [wdiv,heq.fderiv_eq,heq.eq_of_nhds]
    exact wdiv_half_field (hρ t)
      (smoothSlice (smooth_D hU hρ hr (smooth_time hU)) univ_mem) c hx
  refine hb.trans ?_
  rw [add_assoc]
  exact congrArg₂ (· + ·) hh (moving_pairing (hρ t) G c x hx)

end ComplexFiberBundle.Geometry.Mabuchi.Delta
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
namespace ComplexFiberBundle.Geometry.Mabuchi.Delta

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

theorem horizontal_logRatio (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (t : ℝ) (G : RealGradient (ρ t) (timePotential U t))
    (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
    let w := movingW ρ U c t x
    horizontal ρ U (logRatio Ω ρ) t (c.param x) =
      traceA (ρ t c x) (curv (acceleration ρ U t ∘ c.param) x) +
      (1/2:ℝ) * G.pairing G (c.param x) - 2*curv (logDens (Ω c)) x w (J n w) := by
  have hn : univ ×ˢ c.dom ∈ 𝓝 (t,x) := prod_mem_nhds univ_mem (c.openDom.mem_nhds hx)
  rw [horizontal_chart hU hρ hr he (smooth_logRatio hΩ hρ hr) t c x hx]
  have hm : localH (movingW ρ U c) (movingZ ρ U c)
      (fun s => logRatio Ω ρ s ∘ c.param) t x =
      localH (movingW ρ U c) (movingZ ρ U c) (fun s => logDens (ρ s c)) t x -
      localH (movingW ρ U c) (movingZ ρ U c) (fun _ => logDens (Ω c)) t x := by
    refine localH_sub (smooth_W_chart hU hρ hr t c x hx) (smooth_Z_chart hU hρ hr t c x hx)
      ?_ ?_ ?_
    · filter_upwards [hn] with p hp
      exact logDens_smoothAt (η:=fun s => ρ s c) ((hρ p.1).1 c) hp.2
        ((hr c).contDiffAt ((isOpen_univ.prod c.openDom).mem_nhds hp))
    · filter_upwards [hn] with p hp
      exact (density_log_smooth hΩ c hp.2).comp p contDiffAt_snd
    · filter_upwards [hn] with p hp
      exact logRatio_chart hΩ (hρ p.1) c hp.2
  have hfix := horizontal_hessian_fixed (W:=movingW ρ U c) (Z:=movingZ ρ U c)
    (t:=t) (density_log_smooth hΩ c hx) (smooth_W_chart hU hρ hr t c x hx)
    (smooth_Z_chart hU hρ hr t c x hx) rfl
  rw [hm,moving_density hU hρ hr he t G c x hx]
  exact congrArg (fun b => _ - b) hfix

theorem horizontal_path (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (t : ℝ) (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
    let w := movingW ρ U c t x
    horizontal ρ U U t (c.param x) =
      acceleration ρ U t (c.param x) - 2 * Ω c x w (J n w) := by
  rw [horizontal_chart hU hρ hr he hU t c x hx,acceleration,D_chart hρ hU (smooth_time hU) c t hx]
  exact horizontal_potential (W:=movingW ρ U c) (Z:=movingZ ρ U c)
    hU hρ he c hx (smooth_W_chart hU hρ hr t c x hx)
    (smooth_Z_chart hU hρ hr t c x hx) rfl rfl

end ComplexFiberBundle.Geometry.Mabuchi.Delta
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
namespace ComplexFiberBundle.Geometry.Mabuchi.Delta

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

def RicciBound (Ω : Forms n Y) (C : ℝ) : Prop :=
  ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom →
    (∀ w, |curv (logDens (Ω c)) z w (J n w)| ≤ C * Ω c z w (J n w)) ∧
    ∀ {B : Forms n Y}, Kahler B →
      |traceA (B c z) (curv (logDens (Ω c)) z)| ≤ C * traceA (B c z) (Ω c z)

/-- Pointwise comparison. The acceleration Laplacian integrates to zero.
Keeping it here recovers the sign of the quadratic density correction. -/
theorem comparison_at (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    {t δ C A M : ℝ} (hd : 0 < δ) (hC : 0 ≤ C) (hb : RicciBound Ω C)
    (hδ : ∀ y, acceleration ρ U t y * volumeRatio Ω (ρ t) y = δ)
    {ψ : ℝ → ℝ} (hψ : Correction A ψ)
    (hM : ∀ y, U t y ≤ M) (G : RealGradient (ρ t) (timePotential U t)) (k : ℝ) (y : Y) :
    let a := acceleration ρ U t y
    let f := corrected Ω ρ U C ψ
    (-((|k| + C * ((n:ℝ)+1)) * a + (δ * Real.exp (A+C*M+2) * C) * trace (ρ t) Ω y)) ≤
      (k-globalScalar (ρ t) y)*a + (1/2:ℝ)*G.pairing G y +
      lap (ρ t) (acceleration ρ U t) y + horizontal ρ U f t y +
      a * lap (ρ t) (f t) y := by
  obtain ⟨c,z,hx,rfl⟩ := Orbit.covered (n:=n) y
  let x := Orbit.realFrame n z
  have hs := smoothSlice (smooth_D hU hρ hr (smooth_time hU)) (t:=t) univ_mem
  have hf := smoothSlice (smooth_corrected hΩ hU hρ hr C hψ.smooth) (t:=t) univ_mem
  have ha := acceleration_eq (ρ:=ρ) (U:=U) hΩ (hρ t) hδ (c.param x)
  have hap : 0 ≤ acceleration ρ U t (c.param x) := by rw [ha]; positivity
  let α := deriv ψ (tilt Ω ρ U C t (c.param x)) + 1
  have h₀ : 0 ≤ α := by unfold α; linarith [hψ.low (tilt Ω ρ U C t (c.param x))]
  have h₁ : α ≤ 1 := by unfold α; linarith [hψ.high (tilt Ω ρ U C t (c.param x))]
  have heq : α - 1 = deriv ψ (tilt Ω ρ U C t (c.param x)) := add_sub_cancel_right _ _
  have hE := active_bound (A:=A) hC (hM (c.param x)) hd.le ha h₁ (fun hi => by
    unfold α
    rw [hψ.inactive (tilt Ω ρ U C t (c.param x)) hi,neg_add_cancel])
  have hh := horizontal_corrected hΩ hU hρ hr C t (c.param x) hψ
  rw [horizontal_logRatio hΩ hU hρ hr he t G c x hx,
    horizontal_path hU hρ hr he t c x hx,← heq] at hh
  obtain ⟨hL,hX,hv⟩ := vertical_bound hΩ hU hρ hr he (t:=t) (C:=C) hd.le hδ hψ c x hx
  rw [← heq] at hv
  have hN := (abs_le.mp ((hb c x hx).1 (movingW ρ U c t x))).1
  rw [← neg_mul] at hN
  have hR := (abs_le.mp ((hb c x hx).2 (hρ t))).1
  dsimp only
  rw [trace_chart (hρ t) hΩ c hx,lap_chart (hρ t) hs c hx,lap_chart (hρ t) hf c hx]
  exact cutoff_bound hap (G.pairing_nonnegative (hρ t) _) hC (Nat.cast_nonneg _)
    (traceA_nonneg (hρ t) hΩ c hx) hN hR h₀ h₁ hE hL hX hh hv

end ComplexFiberBundle.Geometry.Mabuchi.Delta
end
