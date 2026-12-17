import ComplexFiberBundle.Geometry.Mabuchi.BBWindowFlux
import ComplexFiberBundle.Geometry.Mabuchi.BBLocalKernel
import ComplexFiberBundle.Geometry.Mabuchi.BBUniformPSHNear
import ComplexFiberBundle.Geometry.Mabuchi.BBUniformTaylor
import ComplexFiberBundle.Geometry.Mabuchi.KernelNeighborhood
import ComplexFiberBundle.Geometry.Mabuchi.StripDensity
import Batteries.Tactic.OpenPrivate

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
open Delta
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y]
    {Ω : Forms n Y} {ρ : ℕ → ℝ → Forms n Y} {U : ℝ → Y → ℝ}
    {V : ℕ → ℝ → Y → ℝ} {η : Y → ℝ} {χ : ℝ → ℝ} {A C : ℝ}

open Metric
open private strip_slice_jet jet_add_iff from ComplexFiberBundle.Geometry.Mabuchi.StripDensity

theorem kernel_window_data (hK : LocalKernelLimit n)
    (hp : ∀ j, PotentialPath Ω (ρ j) (V j))
    (hs : StripApproximation Ω U V) (hU : StripBounds n U)
    (c : Patch n Y) {z : Coord n} {r : ℝ} (hr : 0 < r)
    (hd : closedBall z (2*(2*r)) ⊆ c.dom)
    {ψ : Y → ℝ} (hψ : SmoothPotential (n:=n) ψ)
    (hcurv : ∀ x ∈ closedBall z (2*r), curv (ψ ∘ c.param) x = Ω c x) :
    Nonempty (KernelData (fun q => localPath c U q + ψ (c.param q.2)) (closedBall z r)) := by
  have hs' : closedBall z (2*r) ⊆ c.dom :=
    (closedBall_subset_closedBall (by linarith : 2*r ≤ 2*(2*r))).trans hd
  have hall (j : ℕ) (c : Patch n Y) (p : StripPoint n) (hx : p.2 ∈ c.dom) :
      ContDiffAt ℝ ∞ (localPath c (V j)) p :=
    ((hp j).smooth c).contDiffAt ((isOpen_univ.prod c.openDom).mem_nhds ⟨mem_univ _,hx⟩)
  have ha := uniform_psh_near hall hs c _ (isCompact_closedBall z (2*r)) hs' hψ hcurv
  have h₂ : 0 < 2*r := by positivity
  refine hK z r hr _ (strip_weight_continuous ha) ha (uniform_taylor hs hψ c h₂ hd) ?_ ?_
  · rintro ⟨t,x⟩ ⟨ht,hx⟩ hg
    have hx' : x ∈ c.dom := hs' (closedBall_subset_closedBall (by linarith : r ≤ 2*r) hx)
    have he := (strip_good_iff hψ c (hU.diff c) ht hx').mp hg
    obtain ⟨hn,hj⟩ := strip_slice_jet hU.start hU.finish c (hU.diff c) ht hx' he
    exact (jet_add_iff hn ((hψ.2 c).contDiffAt (c.openDom.mem_nhds hx'))).mpr hj
  · rintro ⟨t,x⟩ ⟨ht,hx⟩ hg
    have hx' : x ∈ closedBall z (2*r) := closedBall_subset_closedBall (by linarith : r ≤ 2*r) hx
    exact strip_curv_nonneg hp hs hψ hU.start hU.finish c (hU.diff c)
      ht (hs' hx') (hcurv x hx') hg

/-- Each point admits a spatial neighborhood on which both potentials
have global smooth representatives and a kernel family on a larger ball. -/
theorem volume_window [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y] (hK : LocalKernelLimit n)
    (hp : ∀ j, PotentialPath Ω (ρ j) (V j)) (hs : StripApproximation Ω U V)
    (hU : StripBounds n U) (y : Y) :
    ∃ W : VolumeWindow Ω U, y ∈ W.c.param '' interior W.K := by
  let c := selectedChart n y
  let z := reader c y
  have hz : z ∈ c.dom := (readSpec c (selected_mem _)).1
  have he : c.param z = y := (readSpec c (selected_mem _)).2.1
  obtain ⟨r,ψ,ℓ,hr,hd,hψ,hℓ,hc,hl⟩ := local_kernel_neighborhood (hp 0).base c hz
  let s := r/4
  have hs₀ : 0 < s := by unfold s; positivity
  have h₁ : closedBall z (2*(2*s)) ⊆ c.dom := by
    rw [show 2*(2*s) = r by unfold s; ring]
    exact hd
  have h₂ : closedBall z (2*s) ⊆ closedBall z r :=
    closedBall_subset_closedBall (by unfold s; linarith)
  have h₃ : closedBall z s ⊆ closedBall z r :=
    closedBall_subset_closedBall (by unfold s; linarith)
  have h₄ : closedBall z (s/2) ⊆ interior (closedBall z s) :=
    (closedBall_subset_ball (by linarith : s/2 < s)).trans
      (interior_maximal ball_subset_closedBall isOpen_ball)
  have h₅ := (h₄.trans interior_subset).trans h₃
  obtain ⟨D⟩ := kernel_window_data hK hp hs hU c hs₀ h₁ hψ
    (fun x hx => (hc x (h₂ hx)).self_of_nhds)
  let W : VolumeWindow Ω U := ⟨c,closedBall z (s/2),closedBall z s,
    isCompact_closedBall _ _,h₄,h₃.trans hd,ψ,ℓ,hψ,hℓ,
    fun x hx => (hc x (h₅ hx)).self_of_nhds,fun x hx => hl x (h₅ hx),D⟩
  exact ⟨W,z,interior_maximal ball_subset_closedBall isOpen_ball
    (mem_ball_self (half_pos hs₀)),he⟩

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
