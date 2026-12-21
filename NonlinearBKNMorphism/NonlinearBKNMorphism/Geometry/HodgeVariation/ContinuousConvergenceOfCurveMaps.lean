import NonlinearBKNMorphism.Geometry.HodgeVariation.ExcludeMovingDiskOscillation
import NonlinearBKNMorphism.Geometry.HodgeVariation.MetricDiskRescaling
import NonlinearBKNMorphism.Geometry.HodgeVariation.OscillationSelection
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

namespace Brody
variable {S : Type v} [MetricSpace S] {A ι : Type*} [MetricSpace A]
  {D : A → Curve.{u,v} S} {p : Filter ι} [p.NeBot] {b : ι → A} {a : A}
  {f : ι → ℂ → S} {δ : ℝ} {d : ℕ}

theorem affine_disk {C : Curve.{u,v} S} {g : ℂ → S} {x a : ℂ} {l : ℝ}
    (h : DiskAt C g (a + l • x)) :
    DiskAt C (fun z => g (a + l • z)) x := by
  let r := fun z : ℂ => a + l • z
  have hr : AnalyticAt ℂ r x := by
    change AnalyticAt ℂ (fun z => a + l • z) x
    simp only [← Complex.coe_smul]
    change AnalyticAt ℂ (fun z : ℂ => a + (l : ℂ) * z) x
    fun_prop
  refine ⟨h.1.comp (f := r) hr.continuousAt,fun e he => ?_⟩
  exact (h.2 e he).comp (f := r) hr

theorem disk_oscillation [CompactSpace S] (hD : HasGenus S d) (h2 : 2 ≤ d)
    (charts : MovingCharts D) (hb : Tendsto b p (𝓝 a)) (f : ι → ℂ → S) (x : ℂ)
    (r : ℝ) (hr : 0 < r)
    (hf : ∀ᶠ i in p, ∀ w ∈ Metric.closedBall x r, DiskAt (D (b i)) (f i) w)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ i in p, ∀ w ∈ Metric.ball x t, dist (f i w) (f i x) < ε := by
  obtain ⟨δ,hδ,hR⟩ := uniformMovingDisk charts a
  let ρ := min ε (δ/2)
  have hρ : 0 < ρ := lt_min hε (half_pos hδ)
  by_contra h
  have hh : ¬ ∃ t : ℝ, 0 < t ∧ ∀ᶠ i in p, ∀ w ∈ Metric.ball x t, dist (f i w) (f i x) < ρ := by
    rintro ⟨t,ht,hu⟩
    exact h ⟨t,ht,hu.mono (fun _ H w hw => (H w hw).trans_le (min_le_left _ _))⟩
  obtain ⟨idx,hidx,hf',hbad⟩ := select_disks hb hr hρ hf hh
  have hs (n : ℕ) : ∃ (a' : ℂ) (l : ℝ), 0 < l ∧
      (∃ t ∈ Metric.closedBall (0 : ℂ) 1, ρ ≤ dist (f (idx n) a') (f (idx n) (a' + l • t))) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) ((n : ℝ)+2), a' + l • z ∈ Metric.ball x r ∧
        ∀ w ∈ Metric.ball z (1/4),
          dist (f (idx n) (a' + l • w)) (f (idx n) (a' + l • z)) ≤ ρ := by
    obtain ⟨w,hw,h₁,h₂⟩ := hbad n
    exact rescale_disk hr hρ (by simp) (fun y hy => (hf' n y hy).1.continuousWithinAt)
      hw (Metric.mem_closedBall_self (half_pos hr).le) h₁ h₂
  choose A' l _ ht hk using hs
  let g := fun n z => f (idx n) (A' n + l n • z)
  have hu : Small D (b ∘ idx) g atTop δ := by
    intro z
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop
      (dist z (0:ℂ)))] with n hn
    have hz : z ∈ Metric.closedBall (0:ℂ) ((n:ℝ)+2) := by
      rw [Metric.mem_closedBall]
      exact hn.trans (le_add_of_nonneg_right (by norm_num))
    intro w hw
    have hw' : w ∈ Metric.closedBall (0:ℂ) ((n:ℝ)+2) := by
      rw [Metric.mem_closedBall]
      have hz' : dist z (0:ℂ) ≤ (n:ℝ) := hn
      exact (dist_triangle w z (0:ℂ)).trans (by linarith only [hz',Metric.mem_ball.mp hw])
    exact ⟨affine_disk (hf' n _ (Metric.ball_subset_closedBall (hk n w hw').1)),
      ((hk n z hz).2 w hw).trans (min_le_right _ _)⟩
  apply no_oscillation hD h2 hidx hu hδ hR hρ
  intro i
  simpa only [g,smul_zero,add_zero] using ht i

end Brody
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end





open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas


/-- Continuous convergence of holomorphic maps between varying curves
of genus at least two, from convergence at the point of evaluation.
No invariant distances or relative Hodge frames are required. -/
theorem moving_convergence {S : Type v} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [ChartedSpace Plane S] {A B ι : Type*} [TopologicalSpace A] [MetricSpace B]
    {C : A → Curve.{u,v} S} {D : B → Curve.{u,v} S}
    {g : ℕ} (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hc : MovingCharts C) (hd : MovingCharts D) {p : Filter ι} [p.NeBot]
    {a : ι → A} {a₀ : A} {b : ι → B} {b₀ : B}
    (ha : Tendsto a p (𝓝 a₀)) (hb : Tendsto b p (𝓝 b₀)) (f : ι → S → S)
    (hf : ∀ᶠ i in p, Continuous (f i) ∧
      HolomorphicMap ((D (b i)).mark ∘ f i ∘ (C (a i)).mark.symm))
    (s t : S) (hs : Tendsto (fun i => f i s) p (𝓝 t)) :
    Tendsto (fun w : ι × S => f w.1 w.2) (p ×ˢ 𝓝 s) (𝓝 t) := by
  let _ : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact Plane S
  let _ := metrizableSpaceMetric S
  exact moving_evaluation hc ha b f hf (Brody.disk_oscillation hg h2 hd hb) s t hs

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end
