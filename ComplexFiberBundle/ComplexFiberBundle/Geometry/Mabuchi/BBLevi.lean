import ComplexFiberBundle.Geometry.Mabuchi.BBGreenData
import ComplexFiberBundle.Geometry.Mabuchi.DeltaBochnerBound
import ComplexFiberBundle.Geometry.Mabuchi.DeltaStripHessian
import ComplexFiberBundle.Geometry.Mabuchi.StripApproximationData

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open IntegralTransport PotentialConnection Orbit Delta WeakGeodesic

namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U h : ℝ → Y → ℝ} {ψ : Y → ℝ}

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
/-- The mixed Levi form of a path independent of imaginary
time, written with the spatial complex Hessian. -/
theorem mixed_jet (hh : SmoothAlong (n := n) univ h) (t : ℝ) (p : Patch n Y) (x : Coord n) (hx : x ∈ p.dom)
    (r s : ℝ) (w : Coord n) :
    mixedValue 0 (localPath p h) (t,x) r s w =
      (r^2 + s^2) * timePotential (timePotential h) t (p.param x) +
      2*r * fderiv ℝ (timePotential h t ∘ p.param) x w +
      2*s * fderiv ℝ (timePotential h t ∘ p.param) x (Complex.I • w) +
      2 * curv (h t ∘ p.param) x w (J n w) := by
  have he := Aubin.stripPair (Ω := fun _ _ => 0)
    (ρ := fun t p => curv (h t ∘ p.param)) hh
    (fun t p z _ a b => by rw [ddc_eq_curv]; simp) p hx t r s w
  exact he

/-- Coordinate expression for L, with the spatial Laplacian still intrinsic. -/
theorem L_chart (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t))
    (hr : Aubin.Regular ρ)
    (he : ∀ t (p : Patch n Y) z, z ∈ p.dom → ∀ a b,
      ρ t p z a b = Ω p z a b + ddc (U t) p z a b)
    (hh : SmoothAlong (n := n) univ h) (t : ℝ) (p : Patch n Y) (x : Coord n) (hx : x ∈ p.dom) :
    let w := movingW ρ U p t x
    L ρ U h t (p.param x) = timePotential (timePotential h) t (p.param x) -
      2 * fderiv ℝ (timePotential h t ∘ p.param) x w +
      2 * curv (h t ∘ p.param) x w (J n w) +
      D ρ U (timePotential U) t (p.param x) * lap (ρ t) (h t) (p.param x) := by
  intro w
  have h₁ := horizontal_chart hU hρ hr he hh t p x hx
  have hs : ContDiffAt ℝ ∞ (localPath p h) (t,x) :=
    (hh p).contDiffAt (prod_mem_nhds univ_mem (p.openDom.mem_nhds hx))
  have h₂ := horizontal_hessian (W := movingW ρ U p) (Z := movingZ ρ U p)
    (f := fun s => h s ∘ p.param) hs (smooth_W_chart hU hρ hr t p x hx)
    (smooth_Z_chart hU hρ hr t p x hx) rfl
  exact congrArg (fun a => a + D ρ U (timePotential U) t (p.param x) *
    lap (ρ t) (h t) (p.param x)) (h₁.trans h₂)

theorem L_fixed (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t))
    (hr : Aubin.Regular ρ)
    (he : ∀ t (p : Patch n Y) z, z ∈ p.dom → ∀ a b,
      ρ t p z a b = Ω p z a b + ddc (U t) p z a b)
    (hψ : SmoothPotential (n := n) ψ) (t : ℝ) (p : Patch n Y) (x : Coord n) (hx : x ∈ p.dom) :
    let w := movingW ρ U p t x
    L ρ U (fun _ => ψ) t (p.param x) =
      2 * curv (ψ ∘ p.param) x w (J n w) +
      D ρ U (timePotential U) t (p.param x) * lap (ρ t) ψ (p.param x) := by
  intro w
  have h₁ := horizontal_chart hU hρ hr he (Aubin.along_const hψ) t p x hx
  have h₂ := horizontal_hessian_fixed (W := movingW ρ U p) (Z := movingZ ρ U p)
    ((hψ.2 p).contDiffAt (p.openDom.mem_nhds hx)) (smooth_W_chart hU hρ hr t p x hx)
    (smooth_Z_chart hU hρ hr t p x hx) rfl
  exact congrArg (fun a => a + D ρ U (timePotential U) t (p.param x) *
    lap (ρ t) ψ (p.param x)) (h₁.trans h₂)

/-- Evaluate the horizontal Levi form on the lift with real time component
one, and trace the vertical Levi form against the current Kähler form. -/
theorem L_mixed (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t))
    (hr : Aubin.Regular ρ)
    (he : ∀ t (p : Patch n Y) z, z ∈ p.dom → ∀ a b,
      ρ t p z a b = Ω p z a b + ddc (U t) p z a b)
    (hh : SmoothAlong (n := n) univ h) (t : ℝ) (p : Patch n Y) (x : Coord n) (hx : x ∈ p.dom) :
    L ρ U h t (p.param x) =
      mixedValue 0 (localPath p h) (t,x) 1 0 (-(movingW ρ U p t x)) +
      D ρ U (timePotential U) t (p.param x) * lap (ρ t) (h t) (p.param x) := by
  rw [L_chart hU hρ hr he hh t p x hx,mixed_jet hh t p x hx]
  simp only [map_neg,neg_apply,neg_neg]
  ring

theorem L_nonneg (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t))
    (hr : Aubin.Regular ρ)
    (he : ∀ t (p : Patch n Y) z, z ∈ p.dom → ∀ a b,
      ρ t p z a b = Ω p z a b + ddc (U t) p z a b)
    (hh : SmoothAlong (n := n) univ h) (t : ℝ) (p : Patch n Y) (x : Coord n) (hx : x ∈ p.dom)
    (hc : 0 ≤ D ρ U (timePotential U) t (p.param x))
    (hpsh : ∀ r s w, 0 ≤ mixedValue 0 (localPath p h) (t,x) r s w) :
    0 ≤ L ρ U h t (p.param x) := by
  rw [L_mixed hU hρ hr he hh t p x hx]
  refine add_nonneg (hpsh _ _ _) (mul_nonneg hc ?_)
  rw [lap_chart (hρ t) (smoothSlice hh univ_mem) p hx]
  refine traceA_nonneg_of_semipos (hρ t) p hx (fun v => by rw [curv_apply,sub_self,zero_div]) ?_
  intro w
  have hv := hpsh 0 0 w
  rw [mixed_jet hh t p x hx] at hv
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,zero_mul,mul_zero] at hv
  exact nonneg_of_mul_nonneg_right hv (by norm_num)

/-- A reference potential only needs to recover Ω at the evaluation point. -/
theorem L_potential (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t))
    (hr : Aubin.Regular ρ)
    (he : ∀ t (p : Patch n Y) z, z ∈ p.dom → ∀ a b,
      ρ t p z a b = Ω p z a b + ddc (U t) p z a b)
    (hψ : SmoothPotential (n := n) ψ) (t : ℝ) (p : Patch n Y) (x : Coord n) (hx : x ∈ p.dom)
    (hcurv : curv (ψ ∘ p.param) x = Ω p x) :
    L ρ U (fun s y => U s y + ψ y) t (p.param x) =
      ((n:ℝ) + 1) * D ρ U (timePotential U) t (p.param x) := by
  let H := fun s y => U s y + ψ y
  let w := movingW ρ U p t x
  let v := timePotential U t ∘ p.param
  have hH : SmoothAlong (n := n) univ H := fun c => (hU c).add (Aubin.along_const hψ c)
  have hs : timePotential H = timePotential U := by
    funext s y
    exact ((timeAt hU (t := s) univ_mem y).add_const (ψ y)).deriv
  have hjet : curv (H t ∘ p.param) x = ρ t p x := by
    have hu := smoothSlice hU (t := t) univ_mem
    have hu' := (hu.2 p).contDiffAt (p.openDom.mem_nhds hx)
    have hψ' := (hψ.2 p).contDiffAt (p.openDom.mem_nhds hx)
    change curv (fun z => (U t ∘ p.param) z + (ψ ∘ p.param) z) x = _
    rw [curv_add hu' hψ',hcurv]
    ext a b
    rw [add_apply,add_apply,he t p x hx,ddc_eq_curv,add_comm]
  have hw : ρ t p x w (J n w) = (1/2:ℝ) * fderiv ℝ v x w := by
    change ρ t p x ((1/2:ℝ) • field (ρ t) (timePotential U t) p x) (J n w) = _
    rw [map_smul,smul_apply,smul_eq_mul,J_apply,scalar_field_gradient (hρ t) _ p x hx]
  have hc : D ρ U (timePotential U) t (p.param x) =
      timePotential (timePotential U) t (p.param x) - fderiv ℝ v x w :=
    D_chart hρ hU (smooth_time hU) p t hx
  change L ρ U H t (p.param x) = _
  rw [L_chart hU hρ hr he hH t p x hx,hs,
    lap_chart (hρ t) (smoothSlice hH univ_mem) p hx,hjet,traceA_self (hρ t) p hx,hc]
  change timePotential (timePotential U) t (p.param x) - 2 * fderiv ℝ v x w +
    2 * ρ t p x w (J n w) + _ = _
  rw [hw]
  ring

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
