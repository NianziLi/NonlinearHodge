import ComplexFiberBundle.Geometry.Mabuchi.BergmanCircleConvolution
import ComplexFiberBundle.Geometry.Mabuchi.StripApproximationData
import ComplexFiberBundle.Geometry.Mabuchi.BergmanPlaneJet
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set Topology Metric MeasureTheory
open scoped ContDiff Convolution Real
open NzLean.HolomorphicConnections.FiberSmoothing
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
variable {n : ℕ}

open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
open private secondChain from ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry

/-- The affine complex line used to probe the strip, suppressing the
angular coordinate of its first component. -/
def stripAxis (a b : ℝ) (w : Coord n) : ℂ →L[ℝ] StripPoint n :=
  (a • Complex.reCLM + b • Complex.imCLM).prod
    (((ContinuousLinearMap.id ℂ ℂ).smulRight w).restrictScalars ℝ)

theorem stripAxis_apply (a b : ℝ) (w : Coord n) (p : StripPoint n) (t : ℂ) :
    p + stripAxis a b w t = (p.1 + t.re*a + t.im*b,p.2 + t • w) := by
  apply Prod.ext
  · change p.1 + (a*t.re+b*t.im) = p.1 + t.re*a + t.im*b
    ring
  · rfl

theorem mixedValue_leviT (p : StripPoint n) {H : StripPoint n → ℝ}
    (hH : ContDiffAt ℝ ∞ H p) (a b : ℝ) (w : Coord n) :
    mixedValue 0 H p a b w = 4 * leviT (fun t => H (p + stripAxis a b w t)) 0 := by
  let L := stripAxis a b w
  let T := fun t : ℂ => p + L t
  have ht : T 0 = p := by simp [T]
  have hc : ContDiff ℝ ∞ T := contDiff_const.add L.contDiff
  have hd : fderiv ℝ T = fun _ => L := funext fun t => (L.hasFDerivAt.const_add p).fderiv
  have h₁ : L 1 = (a,w) := by
    simpa [L] using stripAxis_apply a b w 0 1
  have h₂ : L Complex.I = (b,Complex.I • w) := by
    simpa [L] using stripAxis_apply a b w 0 Complex.I
  have hh (v : ℂ) : fderiv ℝ (fderiv ℝ (H ∘ T)) 0 v v =
      fderiv ℝ (fderiv ℝ H) p (L v) (L v) := by
    rw [secondChain H T 0 (ht.symm ▸ hH) hc.contDiffAt,ht,hd,fderiv_fun_const]
    simp
  change mixedValue 0 H p a b w = 4 * leviT (H ∘ T) 0
  rw [leviT,hh,hh,h₁,h₂,mixedValue]
  simp only [Pi.zero_apply,zero_apply]
  ring

/-- A lower support on each complex line through the given point.
The test function is centered at the origin in the parameter plane. -/
def LineSupport (G : StripPoint n → ℝ) (p : StripPoint n) : Prop :=
  ∀ (a b : ℝ) (w : Coord n), ∃ g : ℂ → ℝ,
    ContDiffAt ℝ 2 g 0 ∧ 0 ≤ leviT g 0 ∧ g 0 = G p ∧
      ∀ᶠ t in 𝓝 (0:ℂ), g t ≤ G (p.1 + t.re*a + t.im*b,p.2 + t • w)

variable {G : StripPoint n → ℝ} {K : Set (StripPoint n)}

/-- Translations commute with the affine strip lines. The uniform
collar supplied by the extension gives a common disk radius at all
points in the support of the convolution kernel. -/
theorem translated_line_support {F : StripPoint n → ℝ} {p : StripPoint n} {h : ℝ} (hh : 0 < h)
    (hs : ∀ q ∈ closedBall p (2*h), LineSupport G q ∧ F q = G q)
    (a b : ℝ) (w : Coord n) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ y ∈ closedBall (0:StripPoint n) h,
      let f := fun z => F (p + stripAxis a b w z - y)
      ∀ z ∈ ball (0:ℂ) R, ∃ g : ℂ → ℝ, ContDiffAt ℝ 2 g 0 ∧ 0 ≤ leviT g 0 ∧
        g 0 = f z ∧ ∀ᶠ t in 𝓝 (0:ℂ), g t ≤ f (z+t) := by
  let L := stripAxis a b w
  have hnear : ∀ᶠ z in 𝓝 (0:ℂ), ‖L z‖ < h := by
    have h0 : ‖L 0‖ < h := by simpa using hh
    exact L.continuous.continuousAt.norm.tendsto.eventually (gt_mem_nhds h0)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hnear
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with R hR
  intro y hy
  dsimp only
  intro z hz
  have hinc (s : ℂ) (hsm : s ∈ ball (0:ℂ) R) : p + L s - y ∈ closedBall p (2*h) := by
    have h₁ : ‖L s‖ < h := hr' (ball_subset_ball (le_of_lt hR) hsm)
    have h₂ : ‖y‖ ≤ h := by simpa only [mem_closedBall,dist_zero_right] using hy
    rw [mem_closedBall,dist_eq_norm,show p + L s - y - p = L s - y by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨hps,he⟩ := hs _ (hinc z hz)
  obtain ⟨g,hg,hl,hz',hu⟩ := hps a b w
  refine ⟨g,hg,hl,hz'.trans he.symm,?_⟩
  have hzt : ∀ᶠ t in 𝓝 (0:ℂ), z+t ∈ ball (0:ℂ) R :=
    (continuousAt_const.add continuousAt_id).tendsto
      (isOpen_ball.mem_nhds (show z + 0 ∈ ball (0:ℂ) R from by simpa using hz))
  filter_upwards [hu,hzt] with t ht ht'
  change g t ≤ F (p + L (z+t) - y)
  rw [(hs _ (hinc _ ht')).2,show p + L (z+t) - y = (p + L z - y) + L t by
    rw [map_add]; abel,stripAxis_apply]
  exact ht

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
