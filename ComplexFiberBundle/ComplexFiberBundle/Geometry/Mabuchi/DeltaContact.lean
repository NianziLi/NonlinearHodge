import ComplexFiberBundle.Geometry.Mabuchi.DeltaGradientSquare
import ComplexFiberBundle.Geometry.Mabuchi.RoofDensity
noncomputable section
open Filter Set MeasureTheory
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open IntegralTransport PotentialConnection WeakGeodesic OrbitMinimum
namespace ComplexFiberBundle.Geometry.Mabuchi.Aubin

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

open private Jet line_jet jet_min jet_add jet_sub jet_mul jet_const jet_id from
  ComplexFiberBundle.Geometry.Mabuchi.MabuchiStripComparison

/-- A quadratic lower barrier has time second derivative two. -/
def lowerDifference (U : ℝ → Y → ℝ) (e m b : ℝ) (t : ℝ) (y : Y) :=
  U t y - U e y - (m*t + b + t*t)

private theorem contact_direction (hU : SmoothAlong (n := n) univ U)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {e m b : ℝ}
    (hm : ∀ s ∈ Icc (0:ℝ) 1, ∀ y, lowerDifference U e m b t (c.param z) ≤
      lowerDifference U e m b s y)
    (r : ℝ) (w : Coord n) :
    fderiv ℝ (fderiv ℝ (localPath c U)) (e,z) (0,w) (0,w) + 2*r^2 ≤
      fderiv ℝ (fderiv ℝ (localPath c U)) (t,z) (r,w) (r,w) := by
  let F := localPath c U
  have hj (u a : ℝ) := line_jet (isOpen_univ.prod c.openDom) (f := F) (hU c)
    (show (u,z) ∈ univ ×ˢ c.dom from ⟨mem_univ _,hz⟩) (a,w)
  let p := fun s : ℝ => t + s*r
  have hp : Jet p r 0 := by
    simpa only [zero_mul,one_mul,add_zero,zero_add] using
      (jet_add (jet_const t) (jet_mul jet_id (jet_const r)))
  have hq := jet_add (jet_add (jet_mul (jet_const m) hp) (jet_const b)) (jet_mul hp hp)
  have hd := jet_sub (jet_sub (hj t r) (hj e 0)) hq
  have hmin : IsLocalMin (fun s : ℝ =>
      F ((t,z) + s • (r,w)) - F ((e,z) + s • ((0:ℝ),w)) - (m * p s + b + p s * p s)) 0 := by
    have hc : Continuous p := continuous_const.add (continuous_id.mul continuous_const)
    have h0 : p 0 = t := by simp [p]
    have he : ∀ᶠ s in 𝓝 (0:ℝ), p s ∈ Ioo (0:ℝ) 1 :=
      (hc.continuousAt).eventually (isOpen_Ioo.eventually_mem (h0.symm ▸ ht))
    filter_upwards [he] with s hs
    have h := hm (p s) ⟨hs.1.le,hs.2.le⟩ (c.param (z + s • w))
    simpa only [lowerDifference,F,localPath,p,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul,mul_zero,zero_mul,zero_smul,add_zero] using h
  have h := (jet_min hd hmin).2
  dsimp only [F] at h
  linarith only [h]

/-- At interior contact the full space-time Hessian of the solution
dominates the spatial Hessian at the endpoint and the barrier curvature. -/
theorem contact_pair (hU : SmoothAlong (n := n) univ U)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {e m b : ℝ}
    (hm : ∀ s ∈ Icc (0:ℝ) 1, ∀ y, lowerDifference U e m b t (c.param z) ≤
      lowerDifference U e m b s y)
    (r : ℝ) (w : Coord n) :
    2*r^2 + 2 * ρ e c z w (Complex.I • w) ≤
      r^2 * timePotential (timePotential U) t (c.param z) +
      2*r * fderiv ℝ (timePotential U t ∘ c.param) z w +
      2 * ρ t c z w (Complex.I • w) := by
  have h₁ := contact_direction hU c hz ht hm r w
  have h₂ := contact_direction hU c hz ht hm 0 (Complex.I • w)
  have h₃ := stripPair hU he c hz t r 0 w
  have h₄ := stripPair hU he c hz e 0 0 w
  linarith only [h₁,h₂,h₃,h₄]

variable [CompactSpace Y] [T2Space Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

open private family_coeff_pos from ComplexFiberBundle.Geometry.Mabuchi.MabuchiFiberIntegration
open private gradPair from ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeLieDerivative

theorem contact_volume (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t))
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {e m b : ℝ} (y : Y)
    (hm : ∀ s ∈ Icc (0:ℝ) 1, ∀ x, lowerDifference U e m b t y ≤
      lowerDifference U e m b s x) :
    2 ≤ stripSpeed ρ U t y ∧ volumeRatio Ω (ρ e) y ≤ volumeRatio Ω (ρ t) y := by
  obtain ⟨c,z,hz,rfl⟩ := patchCover (n := n) y
  have hd := contact_pair hU he c hz ht hm
  have ha := ((hρ e).1 c).2.2 z hz
  have hb := ((hρ t).1 c).2.2 z hz
  constructor
  · let X := field (ρ t) (timePotential U t) c z
    have hg : ρ t c z X (Complex.I • X) = fderiv ℝ (timePotential U t ∘ c.param) z X :=
      DFunLike.congr_fun (gradPair (ρ t c) (timePotential U t ∘ c.param) hb.2.2.1) X
    have hp : 0 ≤ ρ e c z X (Complex.I • X) := by
      by_cases hx : X = 0
      · simp [hx]
      exact (ha.2.2.1 X hx).le
    have h := hd 2 (-X)
    simp only [smul_neg,map_neg,neg_apply,neg_neg,hg] at h
    rw [stripSpeed,actionInPatch (hρ t) (smoothTime hU univ_mem) c hz]
    dsimp only [X] at h hp
    linarith only [h,hp]
  · rw [volumeRatio_chart hΩ (hρ e) c hz,volumeRatio_chart hΩ (hρ t) c hz]
    apply div_le_div_of_nonneg_right _ (family_coeff_pos hΩ c hz).le
    exact volumeCoefficient_le _ _ ha.1 ha.2.1 ha.2.2.1 hb.1 hb.2.1 hb.2.2.1
      (fun w => by linarith only [hd 0 w])

end ComplexFiberBundle.Geometry.Mabuchi.Aubin
end
