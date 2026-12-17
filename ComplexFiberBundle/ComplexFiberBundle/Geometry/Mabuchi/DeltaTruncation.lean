import ComplexFiberBundle.Geometry.Mabuchi.DeltaMaterial
import ComplexFiberBundle.Geometry.Mabuchi.MabuchiLogRatio
import ComplexFiberBundle.Geometry.Mabuchi.SmoothConvexCut
import ComplexFiberBundle.Geometry.Mabuchi.DeltaCutoffBound
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKScalarVariation
import ComplexFiberBundle.Geometry.Mabuchi.DeltaIntegral
import ComplexFiberBundle.Geometry.Mabuchi.TraceComposition
import ComplexFiberBundle.Geometry.Mabuchi.GlobalScalarCurvature
import ComplexFiberBundle.Geometry.Mabuchi.DeltaLocalCalculus
import ComplexFiberBundle.Geometry.Mabuchi.DeltaTransfer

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

/-- Difference between the smoothed maximum and the identity. -/
structure Correction (A : ℝ) (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  low : ∀ x, -1 ≤ deriv ψ x
  high : ∀ x, deriv ψ x ≤ 0
  convex : ∀ x, 0 ≤ deriv (deriv ψ) x
  inactive : ∀ x, x+A ≤ -2 → deriv ψ x = -1
  endpoint : ∀ x, 2 ≤ x+A → deriv ψ x = 0

theorem exists_correction (A : ℝ) : ∃ ψ : ℝ → ℝ, Correction A ψ := by
  obtain ⟨χ,hχ,_,_,h₁,h₂,h₃,h₄⟩ := smoothConvexCut
  let ψ := fun x => χ (x+A) - (x+A)
  have hψ : deriv ψ = fun x => deriv χ (x+A) - 1 := by
    funext x
    have hd := (hasDerivAt_id' x).add_const A
    simpa only [ψ,Function.comp_def,mul_one,Pi.sub_def] using
      (((hχ.differentiable (by simp) (x+A)).hasDerivAt.comp x hd).sub hd).deriv
  have hdχ : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2
  refine ⟨ψ,?_,?_,?_,?_,?_,?_⟩
  · exact (hχ.comp (contDiff_id.add contDiff_const)).sub (contDiff_id.add contDiff_const)
  · intro x
    rw [hψ]
    linarith [(h₁ (x+A)).1]
  · intro x
    rw [hψ]
    linarith [(h₁ (x+A)).2]
  · intro x
    rw [hψ]
    have hd := (hasDerivAt_id' x).add_const A
    have hh := ((hdχ.differentiable (by simp) (x+A)).hasDerivAt.comp x hd).sub_const 1
    rw [show deriv (fun y => deriv χ (y+A) - 1) x = _ from hh.deriv,mul_one]
    exact h₂ _
  · intro x hx
    simp [hψ,h₃ (x+A) hx]
  · intro x hx
    simp [hψ,h₄ (x+A) hx]

/-- The vertical volume density relative to the reference form,
on the logarithmic scale. -/
def logRatio (Ω : Forms n Y) (ρ : ℝ → Forms n Y) (t : ℝ) (y : Y) : ℝ :=
  Real.log (volumeRatio Ω (ρ t) y)

def tilt (Ω : Forms n Y) (ρ : ℝ → Forms n Y) (U : ℝ → Y → ℝ)
    (C t : ℝ) (y : Y) : ℝ := logRatio Ω ρ t y + C * U t y

def corrected (Ω : Forms n Y) (ρ : ℝ → Forms n Y) (U : ℝ → Y → ℝ)
    (C : ℝ) (ψ : ℝ → ℝ) (t : ℝ) (y : Y) : ℝ := ψ (tilt Ω ρ U C t y)

abbrev acceleration (ρ : ℝ → Forms n Y) (U : ℝ → Y → ℝ) :=
  D ρ U (timePotential U)

omit [CompactSpace Y] [T2Space Y] in
theorem smooth_logRatio (hΩ : Kahler Ω) (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ) :
    SmoothAlong (n:=n) univ (logRatio Ω ρ) := by
  intro c p hp
  have hr' := (hr c).contDiffAt ((isOpen_univ.prod c.openDom).mem_nhds hp)
  have hs : ContDiffAt ℝ ∞ (fun z : ℝ × Coord n => logDens (ρ z.1 c) z.2) p :=
    logDens_smoothAt (η:=fun t => ρ t c) ((hρ p.1).1 c) hp.2 hr'
  have ht : ContDiffAt ℝ ∞ (fun z : ℝ × Coord n => logDens (Ω c) z.2) p :=
    (density_log_smooth hΩ c hp.2).comp p contDiffAt_snd
  apply (hs.sub ht).contDiffWithinAt.congr
  · intro q hq
    exact logRatio_chart hΩ (hρ q.1) c hq.2
  · exact logRatio_chart hΩ (hρ p.1) c hp.2

omit [CompactSpace Y] [T2Space Y] in
theorem smooth_tilt (hΩ : Kahler Ω) (hU : SmoothAlong (n:=n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ) (C : ℝ) :
    SmoothAlong (n:=n) univ (tilt Ω ρ U C) := by
  intro c
  exact (smooth_logRatio hΩ hρ hr c).add (contDiffOn_const.mul (hU c))

omit [CompactSpace Y] [T2Space Y] in
theorem smooth_corrected (hΩ : Kahler Ω) (hU : SmoothAlong (n:=n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ) (C : ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    SmoothAlong (n:=n) univ (corrected Ω ρ U C ψ) := by
  intro c
  exact hψ.comp_contDiffOn (smooth_tilt hΩ hU hρ hr C c)

/-- The determinant equation only enters at the current time slice. -/
theorem acceleration_eq (hΩ : Kahler Ω) {t δ : ℝ} (hρ : Kahler (ρ t))
    (hδ : ∀ y, acceleration ρ U t y * volumeRatio Ω (ρ t) y = δ) (y : Y) :
    acceleration ρ U t y = δ * Real.exp (-logRatio Ω ρ t y) := by
  have hp := (volumeRatio_volumeOf hΩ hρ).2.1 y
  rw [logRatio,Real.exp_neg,Real.exp_log hp,← hδ y,mul_inv_cancel_right₀ hp.ne']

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

theorem vertical_bound (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b) {t δ C A : ℝ} (hd : 0 ≤ δ)
    (hδ : ∀ y, acceleration ρ U t y * volumeRatio Ω (ρ t) y = δ)
    {ψ : ℝ → ℝ} (hψ : Correction A ψ)
    (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
    let tr := traceA (ρ t c x)
    let L := tr (curv (logRatio Ω ρ t ∘ c.param) x)
    L = -globalScalar (ρ t) (c.param x) - tr (curv (logDens (Ω c)) x) ∧
    -acceleration ρ U t (c.param x) * L ≤ tr (curv (acceleration ρ U t ∘ c.param) x) ∧
    deriv ψ (tilt Ω ρ U C t (c.param x)) *
      (L + C * ((n:ℝ) - tr (Ω c x))) ≤
      tr (curv (corrected Ω ρ U C ψ t ∘ c.param) x) := by
  have hL := ((smoothSlice (smooth_logRatio hΩ hρ hr) (t:=t) univ_mem).2 c).contDiffAt
    (c.openDom.mem_nhds hx)
  have hT := ((smoothSlice (smooth_tilt hΩ hU hρ hr C) (t:=t) univ_mem).2 c).contDiffAt
    (c.openDom.mem_nhds hx)
  have hu := ((smoothSlice hU (t:=t) univ_mem).2 c).contDiffAt (c.openDom.mem_nhds hx)
  refine ⟨?_,?_,?_⟩
  · rw [globalScalar_in_chart (hρ t) c hx,scalar,neg_neg]
    exact (congrArg (traceA (ρ t c x)) (curv_logRatio hΩ (hρ t) c hx)).trans (traceA_sub _ _ _)
  · have ha : acceleration ρ U t ∘ c.param =
        fun z => δ * Real.exp (-((logRatio Ω ρ t ∘ c.param) z)) :=
      funext fun z => acceleration_eq hΩ (hρ t) hδ (c.param z)
    rw [ha,acceleration_eq hΩ (hρ t) hδ]
    exact traceA_curv_exp_neg (hρ t) c hx hL hd
  · obtain ⟨E,hE,hq⟩ := traceA_curv_comp (hρ t) c hx hT ψ hψ.smooth
    have hue : curv (U t ∘ c.param) x = ρ t c x - Ω c x := by
      ext a b
      rw [← ddc_eq_curv,sub_apply,sub_apply,
        he t c x hx]
      ring
    have ht : curv (tilt Ω ρ U C t ∘ c.param) x =
        curv (logRatio Ω ρ t ∘ c.param) x + C • (ρ t c x - Ω c x) := by
      exact (curv_add hL ((contDiffAt_const (c:=C)).mul hu)).trans
        (congrArg (fun B => curv (logRatio Ω ρ t ∘ c.param) x + B)
          ((curv_const_mul hu C).trans (congrArg (fun B => C • B) hue)))
    rw [ht,traceA_add,traceA_smul,traceA_sub,traceA_self (hρ t) c hx] at hq
    exact (le_add_of_nonneg_right (mul_nonneg (hψ.convex _) hE)).trans_eq hq.symm

end ComplexFiberBundle.Geometry.Mabuchi.Delta
end

noncomputable section
open Filter Set
open scoped Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Delta

set_option maxHeartbeats 2400000

variable {n : ℕ} {W V : ℝ → Coord n → Coord n}
  {f g h : ℝ → Coord n → ℝ} {x : Coord n} {t : ℝ}

def localH (W V : ℝ → Coord n → Coord n) (f : ℝ → Coord n → ℝ)
    (t : ℝ) (x : Coord n) :=
  locD W (locD W f) t x + locZ V (locZ V f) t x +
    fderiv ℝ (f t) x (deriv (fun s => W s x) t -
      fderiv ℝ (W t) x (W t x) - fderiv ℝ (V t) x (V t x))

theorem localH_sub (hW : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => W p.1 p.2) (t,x))
    (hV : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => V p.1 p.2) (t,x))
    (hf : ∀ᶠ p in 𝓝 (t,x), ContDiffAt ℝ ∞
      (fun q : ℝ × Coord n => f q.1 q.2) p)
    (hg : ∀ᶠ p in 𝓝 (t,x), ContDiffAt ℝ ∞
      (fun q : ℝ × Coord n => g q.1 q.2) p)
    (he : ∀ᶠ p in 𝓝 (t,x), h p.1 p.2 = f p.1 p.2 - g p.1 p.2) :
    localH W V h t x = localH W V f t x - localH W V g t x := by
  have hD : ∀ᶠ p in 𝓝 (t,x), locD W h p.1 p.2 = locD W f p.1 p.2 - locD W g p.1 p.2 := by
    filter_upwards [eventually_eventually_nhds.mpr he,hf,hg] with p hp h₁ h₂
    exact (locD_congr W (f:=fun s y => f s y - g s y) hp).trans
      (locD_sub W (f:=f) (g:=g) h₁ h₂)
  have hZ : ∀ᶠ p in 𝓝 (t,x), locZ V h p.1 p.2 = locZ V f p.1 p.2 - locZ V g p.1 p.2 := by
    filter_upwards [eventually_eventually_nhds.mpr he,hf,hg] with p hp h₁ h₂
    exact (locZ_congr V (f:=fun s y => f s y - g s y) hp).trans
      (locZ_sub V (f:=f) (g:=g) h₁ h₂)
  have hs : h t =ᶠ[𝓝 x] (f t - g t) :=
    (continuousAt_const.prodMk continuousAt_id).eventually he
  have df : ContDiffAt ℝ ∞ (f t) x := hf.self_of_nhds.comp x (f := fun y => (t,y))
    (contDiffAt_const.prodMk contDiffAt_id)
  have dg : ContDiffAt ℝ ∞ (g t) x := hg.self_of_nhds.comp x (f := fun y => (t,y))
    (contDiffAt_const.prodMk contDiffAt_id)
  unfold localH
  rw [locD_congr (l:=locD W h) (f:=fun s y => locD W f s y - locD W g s y) W hD,
    locZ_congr (l:=locZ V h) (f:=fun s y => locZ V f s y - locZ V g s y) V hZ,
    locD_sub W (locD_smooth hW hf.self_of_nhds) (locD_smooth hW hg.self_of_nhds),
    locZ_sub V (locZ_smooth hV hf.self_of_nhds) (locZ_smooth hV hg.self_of_nhds),
    hs.fderiv_eq,fderiv_sub (df.differentiableAt (by simp)) (dg.differentiableAt (by simp)),
    sub_apply]
  ring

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

/-- The horizontal Hessian expressed in material and Hamiltonian derivatives. -/
def horizontal (ρ : ℝ → Forms n Y) (U f : ℝ → Y → ℝ) (t : ℝ) (y : Y) :=
  D ρ U (D ρ U f) t y +
    Z (ρ t) (timePotential U t) (Z (ρ t) (timePotential U t) (f t)) y +
    (1/2:ℝ) * gradientAction (ρ t) (acceleration ρ U t) (f t) y

theorem horizontal_tilt (hΩ : Kahler Ω) (hU : SmoothAlong (n:=n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ) (C t : ℝ) (y : Y) :
    horizontal ρ U (tilt Ω ρ U C) t y =
      horizontal ρ U (logRatio Ω ρ) t y + C * horizontal ρ U U t y := by
  have hf := smooth_logRatio hΩ hρ hr
  have hg : SmoothAlong (n:=n) univ (fun t y => C * U t y) := fun c =>
    contDiffOn_const.mul (hU c)
  have hv := smoothTime hU (t:=t) univ_mem
  have hu := smoothSlice hU (t:=t) univ_mem
  have h₁ := smoothSlice hf (t:=t) univ_mem
  have h₂ := smoothSlice hg (t:=t) univ_mem
  have hd : gradientAction (ρ t) (acceleration ρ U t) (tilt Ω ρ U C t) y =
      gradientAction (ρ t) (acceleration ρ U t) (logRatio Ω ρ t) y +
      C * gradientAction (ρ t) (acceleration ρ U t) (U t) y := by
    let T := field (ρ t) (acceleration ρ U t)
    have ha := Spatial.read_add T h₁ h₂ y
    have hb := Spatial.read_comp T hu (χ := fun s => C*s)
      (contDiff_const.mul contDiff_id) y
    rw [((hasDerivAt_id' (U t y)).const_mul C).deriv,mul_one] at hb
    exact ha.trans (congrArg (fun a => Spatial.read T (logRatio Ω ρ t) y + a) hb)
  unfold horizontal
  rw [hd]
  unfold tilt
  rw [DD_add hρ hr hU hf hg,DD_const_mul hρ hr hU hU C,
    ZZ_add (hρ t) hv h₁ h₂,ZZ_const_mul (hρ t) hv hu C]
  ring

theorem horizontal_corrected (hΩ : Kahler Ω) (hU : SmoothAlong (n:=n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ) (C t : ℝ) (y : Y)
    {A : ℝ} {ψ : ℝ → ℝ} (hψ : Correction A ψ) :
    deriv ψ (tilt Ω ρ U C t y) *
      (horizontal ρ U (logRatio Ω ρ) t y + C * horizontal ρ U U t y) ≤
      horizontal ρ U (corrected Ω ρ U C ψ) t y := by
  rw [← horizontal_tilt hΩ hU hρ hr]
  let T := tilt Ω ρ U C
  have hf := smooth_tilt hΩ hU hρ hr C
  have hv := smoothTime hU (t:=t) univ_mem
  have hs := smoothSlice hf (t:=t) univ_mem
  have hg : gradientAction (ρ t) (acceleration ρ U t) (corrected Ω ρ U C ψ t) y =
      deriv ψ (T t y) * gradientAction (ρ t) (acceleration ρ U t) (T t) y :=
    Spatial.read_comp (field (ρ t) (acceleration ρ U t)) hs hψ.smooth y
  have p := mul_nonneg (hψ.convex (T t y)) (sq_nonneg (D ρ U T t y))
  have q := mul_nonneg (hψ.convex (T t y))
    (sq_nonneg (Z (ρ t) (timePotential U t) (T t) y))
  unfold horizontal
  rw [hg]
  unfold corrected
  rw [DD_comp hρ hr hU hf hψ.smooth,ZZ_comp (hρ t) hv hs hψ.smooth]
  dsimp only [T] at p q ⊢
  linarith only [p,q]

end ComplexFiberBundle.Geometry.Mabuchi.Delta
end
