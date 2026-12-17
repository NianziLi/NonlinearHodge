import ComplexFiberBundle.Geometry.Mabuchi.PotentialScalarVariation
import ComplexFiberBundle.Geometry.Mabuchi.DeltaIntegral
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open IntegralTransport PotentialConnection
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace ComplexFiberBundle.Geometry.Mabuchi.Delta

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open private derivative_tensor from
  ComplexFiberBundle.Geometry.KahlerFibrations.CscKScalarVariation
open private mixedTimeSpace from
  ComplexFiberBundle.Geometry.Mabuchi.PotentialTimeCalculus

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [T2Space Y] [CompactSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

private theorem form_time (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t))
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (t : ℝ) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    HasDerivAt (fun s => ρ s c z a b)
      (exteriorOne (fun y => ρ t c y ((1/2:ℝ) • field (ρ t) (timePotential U t) c y)) z a b) t := by
  have hu := smoothTime hU (t := t) univ_mem
  change HasDerivAt _ (exteriorOne (fun y => ρ t c y
    (((1/2:ℝ) • field (ρ t) (timePotential U t) c) y)) z a b) t
  rw [half_gradient_exterior (hρ t) hu c z hz]
  have h := ((hasDerivAt_realDDC hU (t := t) univ_mem c z hz a b).div_const 2).const_add
    (Ω c z a b)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  apply h.congr_of_eventuallyEq
  filter_upwards with r
  rw [he r c z hz]
  ring

/-- In a Kähler potential path, logarithmic density varies by the weighted
divergence of half the real gradient of the speed. -/
theorem logDens_time (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t))
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (t : ℝ) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    HasDerivAt (fun s => logDens (ρ s c) z)
      (wdiv (ρ t c) (fun y => (1/2:ℝ) • field (ρ t) (timePotential U t) c y) z) t := by
  refine logDens_variation (η := fun s => ρ s c) c.openDom ((hρ t).1 c) ?_ hz
    (form_time hU hρ he t c z hz)
  exact (contDiffOn_const (c := (1/2:ℝ))).smul
    (scalar_field_smooth (hρ t) (smoothTime hU (t := t) univ_mem) c)

private theorem contraction_deriv {A : ℝ → Bilinear n} {B : Bilinear n}
    {Z : ℝ → Coord n} {b : Coord n} {t : ℝ}
    (hA : HasDerivAt A B t) (hZ : HasDerivAt Z b t) (a : Coord n) :
    HasDerivAt (fun s => A s (Z s) a) (B (Z t) a + A t b a) t := by
  simpa only [add_apply,map_zero,add_zero] using
    (hA.clm_apply hZ).clm_apply (hasDerivAt_const t a)

private theorem contraction_space {A : Coord n → Bilinear n} {Z : Coord n → Coord n}
    {v : Coord n → ℝ} {z : Coord n}
    (hA : DifferentiableAt ℝ A z) (hZ : DifferentiableAt ℝ Z z)
    (he : (fun y => A y (Z y)) =ᶠ[𝓝 z] (-1/2:ℝ) • fderiv ℝ v)
    (w a : Coord n) :
    fderiv ℝ A z w (Z z) a + A z (fderiv ℝ Z z w) a =
      (-1/2:ℝ) * fderiv ℝ (fderiv ℝ v) z w a := by
  have hd : fderiv ℝ ((-1/2:ℝ) • fderiv ℝ v) =
      (-1/2:ℝ) • fderiv ℝ (fderiv ℝ v) :=
    fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ v) (-1/2:ℝ)
  calc
    _ = fderiv ℝ (fun y => A y (Z y)) z w a := by
      rw [(hA.hasFDerivAt.clm_apply hZ.hasFDerivAt).fderiv]
      simp [add_comm]
    _ = _ := by rw [he.fderiv_eq,hd,Pi.smul_apply,smul_apply,smul_apply,smul_eq_mul]

private theorem material_space {W : Coord n → Coord n} {v q : Coord n → ℝ} {z : Coord n}
    (hV : ContDiffAt ℝ ∞ v z) (hq : DifferentiableAt ℝ q z)
    (hW : DifferentiableAt ℝ W z) (a : Coord n) :
    fderiv ℝ (fun y => q y - fderiv ℝ v y (W y)) z a =
      fderiv ℝ q z a - (fderiv ℝ (fderiv ℝ v) z (W z) a +
        fderiv ℝ v z (fderiv ℝ W z a)) := by
  have hV' := (dSmooth hV).differentiableAt (by simp)
  rw [fderiv_fun_sub hq (hV'.clm_apply hW),sub_apply,
    (hV'.hasFDerivAt.clm_apply hW.hasFDerivAt).fderiv]
  simp [add_comm,hV.isSymmSndFDerivAt (by simp) a (W z)]

private theorem eliminate_transport {b r p c e f g k : ℝ} (ht : b + r = -1/2 * p)
    (hc : b = c + e + -1/2 * f) (hs : c + g = -1/2 * k) :
    r - g + e = -1/2 * (p - (k + f)) := by
  linarith only [ht,hc,hs]

private theorem contraction_time {A : ℝ → Bilinear n} {B : Bilinear n}
    {Z : ℝ → Coord n} {b : Coord n} {t : ℝ} {p : ℝ → ℝ} {q : ℝ}
    (hA : HasDerivAt A B t) (hZ : HasDerivAt Z b t) (a : Coord n)
    (hp : HasDerivAt p q t) (hi : ∀ s, A s (Z s) a = (-1/2:ℝ) * p s) :
    B (Z t) a + A t b a = (-1/2:ℝ) * q := by
  have hd := contraction_deriv hA hZ a
  have he : (fun s => A s (Z s) a) = (fun s => (-1/2:ℝ) * p s) := funext hi
  rw [he] at hd
  exact hd.unique (hp.const_mul (-1/2:ℝ))

private theorem apply_transport {A : Bilinear n} {W Z : Coord n → Coord n} {z dZ : Coord n}
    {v q : Coord n → ℝ} {a : Coord n} {b c : ℝ}
    (hV : ContDiffAt ℝ ∞ v z) (hq : DifferentiableAt ℝ q z)
    (hW : DifferentiableAt ℝ W z)
    (ht : b + A dZ a = -1/2 * fderiv ℝ q z a)
    (hc : b = c + A (fderiv ℝ W z (Z z)) a + A (Z z) (fderiv ℝ W z a))
    (hs : c + A (fderiv ℝ Z z (W z)) a =
      -1/2 * fderiv ℝ (fderiv ℝ v) z (W z) a)
    (hi : A (Z z) = (-1/2:ℝ) • fderiv ℝ v z) :
    A (dZ - fderiv ℝ Z z (W z) + fderiv ℝ W z (Z z)) a =
      (-1/2:ℝ) * fderiv ℝ (fun y => q y - fderiv ℝ v y (W y)) z a := by
  rw [hi,smul_apply,smul_eq_mul] at hc
  rw [material_space hV hq hW a,map_add,map_sub,add_apply,sub_apply]
  exact eliminate_transport ht hc hs

/-- Differentiate the Hamiltonian equation in time and along W. Cartan's
formula for the varying form leaves the bracket of ∂ₜ − W and Z. -/
private theorem hamiltonian_time {T : Set (Coord n)} {t : ℝ} {z : Coord n}
    {A : ℝ → Coord n → Bilinear n} {Z : ℝ → Coord n → Coord n}
    {V : ℝ → Coord n → ℝ} {W : Coord n → Coord n} {dZ : Coord n}
    {q : Coord n → ℝ}
    (hT : IsOpen T) (hz : z ∈ T) (hA : LocalKahler T (A t))
    (hB : HasDerivAt (fun s => A s z) (localExterior (fun y => A t y (W y)) z) t)
    (hW : DifferentiableAt ℝ W z) (hZ : DifferentiableAt ℝ (Z t) z)
    (hZ' : HasDerivAt (fun s => Z s z) dZ t)
    (hV : ContDiffAt ℝ ∞ (V t) z) (hq : DifferentiableAt ℝ q z)
    (hmix : ∀ a, HasDerivAt (fun s => fderiv ℝ (V s) z a) (fderiv ℝ q z a) t)
    (hi : ∀ s y, y ∈ T → A s y (Z s y) = (-1/2:ℝ) • fderiv ℝ (V s) y)
    (a : Coord n) :
    A t z (dZ - fderiv ℝ (Z t) z (W z) + fderiv ℝ W z (Z t z)) a =
      (-1/2:ℝ) * fderiv ℝ (fun y => q y - fderiv ℝ (V t) y (W y)) z a := by
  have hA' := (hA.1.contDiffAt (hT.mem_nhds hz)).differentiableAt (by simp)
  have ht := contraction_time hB hZ' a (hmix a) (fun s => by
    rw [hi s z hz,smul_apply,smul_eq_mul])
  have hcartan := cartan_kahler hT hz hA hW (Z t z) a
  have he : (fun y => A t y (Z t y)) =ᶠ[𝓝 z] (-1/2:ℝ) • fderiv ℝ (V t) :=
    (hT.eventually_mem hz).mono fun y hy => hi t y hy
  have hs := contraction_space hA' hZ he (W z) a
  exact apply_transport (Z := Z t) (A := A t z) (dZ := dZ) (a := a)
    hV hq hW ht hcartan hs (hi t z hz)

omit [T2Space Y] [CompactSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
private theorem rotate_skew (hΩ : Kahler Ω) (c : Patch n Y)
    {z : Coord n} (hz : z ∈ c.dom) (v a : Coord n) :
    Ω c z (J n v) a = -Ω c z v (J n a) := by
  have h : Ω c z (J n v) (J n (J n a)) = Ω c z v (J n a) :=
    ((hΩ.1 c).2.2 z hz).2.1 v (J n a)
  rw [J_sq,map_neg] at h
  exact (neg_eq_iff_eq_neg.mp h)

omit [T2Space Y] [CompactSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
private theorem rotate_half_gradient (hΩ : Kahler Ω) (u : Y → ℝ) (c : Patch n Y)
    {z : Coord n} (hz : z ∈ c.dom) :
    Ω c z (J n ((1/2:ℝ) • field Ω u c z)) = (-1/2:ℝ) • fderiv ℝ (u ∘ c.param) z := by
  apply ContinuousLinearMap.ext
  intro a
  rw [rotate_skew hΩ c hz,map_smul,smul_apply,smul_eq_mul,J_apply,
    scalar_field_gradient hΩ u c z hz,smul_apply,smul_eq_mul]
  ring

theorem smooth_W_chart (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (t : ℝ) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord n =>
      (1/2:ℝ) • field (ρ p.1) (timePotential U p.1) c p.2) (t,z) :=
  (contDiffAt_const (c := (1/2:ℝ))).smul
    (field_smooth hρ hr (smooth_time hU) c (q := (t,z)) hz)

theorem smooth_Z_chart (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (t : ℝ) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord n =>
      J n ((1/2:ℝ) • field (ρ p.1) (timePotential U p.1) c p.2)) (t,z) :=
  (J n).contDiff.contDiffAt.comp (t,z) (smooth_W_chart hU hρ hr t c z hz)

/-- For the gradient flow of the speed potential, the material derivative
of W minus the derivative of JW along itself is half the real gradient
of the Mabuchi acceleration. -/
theorem flow_bracket (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t))
    (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (t : ℝ) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    let W := fun (s : ℝ) (y : Coord n) => (1/2:ℝ) • field (ρ s) (timePotential U s) c y
    let Z := fun s y => J n (W s y)
    deriv (fun s => W s z) t - fderiv ℝ (W t) z (W t z) - fderiv ℝ (Z t) z (Z t z) =
      (1/2:ℝ) • field (ρ t) (D ρ U (timePotential U) t) c z := by
  intro W Z
  let V := fun s => timePotential U s ∘ c.param
  let q := timePotential (timePotential U) t ∘ c.param
  let B := deriv (fun s => W s z) t
  let X := B - fderiv ℝ (W t) z (W t z) - fderiv ℝ (Z t) z (Z t z)
  have hτ : DifferentiableAt ℝ (fun s : ℝ => (s,z)) t :=
    differentiableAt_id.prodMk (differentiableAt_const z)
  have hι : DifferentiableAt ℝ (fun y => (t,y)) z :=
    (differentiableAt_const t).prodMk differentiableAt_id
  let P := localExterior (fun y => ρ t c y (W t y)) z
  have hn : univ ×ˢ c.dom ∈ 𝓝 (t,z) := prod_mem_nhds univ_mem (c.openDom.mem_nhds hz)
  have ha' : HasDerivAt (fun s => ρ s c z) P t := by
    refine derivative_tensor (η := fun s => ρ s c) (t := t) (x := z)
      ((hr c).contDiffAt hn) P ?_
    intro a b
    exact form_time hU hρ he t c z hz a b
  have hw := (smooth_W_chart hU hρ hr t c z hz).differentiableAt (by simp)
  have hW : DifferentiableAt ℝ (W t) z :=
    hw.comp z hι
  have ht := hw.comp t hτ
  have hZ : HasFDerivAt (Z t) ((J n).comp (fderiv ℝ (W t) z)) z :=
    (J n).hasFDerivAt.comp z hW.hasFDerivAt
  have hZ' : HasDerivAt (fun s => Z s z) (J n B) t :=
    (J n).hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt
  have hrot : J n X = J n B - fderiv ℝ (Z t) z (W t z) + fderiv ℝ (W t) z (Z t z) := by
    simp only [X,map_sub,hZ.fderiv,ContinuousLinearMap.comp_apply,J_sq,sub_neg_eq_add]
  have hv := smoothTime hU (t := t) univ_mem
  have hV : ContDiffAt ℝ ∞ (V t) z := (hv.2 c).contDiffAt (c.openDom.mem_nhds hz)
  have hq : DifferentiableAt ℝ q z :=
    patchDiff (smoothTime (smooth_time hU) (t := t) univ_mem) c z hz
  have hmix (a : Coord n) :
      HasDerivAt (fun s => fderiv ℝ (V s) z a) (fderiv ℝ q z a) t :=
    mixedTimeSpace (P := V) isOpen_univ c.openDom (smooth_time hU c) (mem_univ t) hz a
  have hc : D ρ U (timePotential U) t ∘ c.param =ᶠ[𝓝 z]
      (fun y => q y - fderiv ℝ (V t) y (W t y)) := by
    filter_upwards [c.openDom.mem_nhds hz] with y hy
    rw [Function.comp_apply,D,gradient_chart (hρ t) hv hv c hy]
    change q y - _ = q y - fderiv ℝ (V t) y ((1/2:ℝ) • field (ρ t) (timePotential U t) c y)
    simp only [V,map_smul,smul_eq_mul]
  have hj : J n X = J n ((1/2:ℝ) • field (ρ t) (D ρ U (timePotential U) t) c z) := by
    apply pairInjective (good_in_chart (hρ t) c hz).2
    rw [rotate_half_gradient (hρ t) _ c hz,hc.fderiv_eq,hrot]
    apply ContinuousLinearMap.ext
    intro a
    exact hamiltonian_time (A := fun s => ρ s c) (Z := Z) (V := V)
      (W := W t) (dZ := J n B) (q := q)
      c.openDom hz ((hρ t).1 c) ha' hW hZ.differentiableAt hZ' hV hq hmix
      (fun s _ hy => rotate_half_gradient (hρ s) (timePotential U s) c hy) a
  simpa only [J_sq,neg_inj] using congrArg (J n) hj

end ComplexFiberBundle.Geometry.Mabuchi.Delta
end
