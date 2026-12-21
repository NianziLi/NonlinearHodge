import NonlinearBKNMorphism.Geometry.HodgeVariation.ControlledEntireRigidity
import NonlinearBKNMorphism.Geometry.HodgeVariation.FromDiskOscillation
import NonlinearBKNMorphism.Geometry.HodgeVariation.BoundedDiskLimit
import NonlinearBKNMorphism.Geometry.HodgeVariation.UniformMovingDisk

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

namespace Brody
variable {S : Type v} [MetricSpace S] {A ι : Type*} [TopologicalSpace A]
  {D : A → Curve.{u,v} S} {p : Filter ι} [p.NeBot] {b : ι → A} {a : A}
  {f : ι → ℂ → S} {g : ℂ → S} {δ : ℝ}

/-- A uniform radius for moving coordinate neighborhoods, with the
chosen chart and its bound allowed to depend on the center. -/
def Radius (D : A → Curve.{u,v} S) (a : A) (δ : ℝ) :=
  ∀ s : S, ∃ (e : ∀ b, OpenPartialHomeomorph (D b).X ℂ) (M : ℝ), 0 < M ∧
    ∀ᶠ b in 𝓝 a, ∀ t ∈ Metric.closedBall s δ,
      Adapted (e b) ((D b).mark t) ∧ ContinuousAt (coordinate D e) (b,t) ∧
      ‖coordinate D e (b,t)‖ ≤ M

def Small (D : A → Curve.{u,v} S) (b : ι → A) (f : ι → ℂ → S)
    (p : Filter ι) (δ : ℝ) : Prop :=
  ∀ z, ∀ᶠ i in p, ∀ w ∈ Metric.ball z (1/4),
    DiskAt (D (b i)) (f i) w ∧ dist (f i w) (f i z) ≤ δ/2

def boundedAt (D : A → Curve.{u,v} S) (e : ∀ b, OpenPartialHomeomorph (D b).X ℂ)
    (s : S) (δ M : ℝ) (b : A) : Prop :=
  ∀ t ∈ Metric.closedBall s δ, Adapted (e b) ((D b).mark t) ∧
    ContinuousAt (coordinate D e) (b,t) ∧ ‖coordinate D e (b,t)‖ ≤ M

theorem limit_in_chart (hb : Tendsto b p (𝓝 a))
    (hg : ∀ z, Tendsto (fun i => f i z) p (𝓝 (g z)))
    (hs : Small D b f p δ)
    {s : S} {e : ∀ b, OpenPartialHomeomorph (D b).X ℂ} {M : ℝ}
    (he : ∀ᶠ b in 𝓝 a, boundedAt D e s δ M b) {z : ℂ} (hz : dist (g z) s < δ/2) :
    let F := e a ∘ (D a).mark ∘ g
    AnalyticAt ℂ F z ∧ ‖deriv F z‖ ≤ 8*M ∧ ContinuousAt g z ∧
      ∀ (t : ι → ℂ), Tendsto t p (𝓝 z) →
        ∀ y, Tendsto (fun i => f i (t i)) p (𝓝 y) → y = g z := by
  let F := e a ∘ (D a).mark ∘ g
  let k := fun i => e (b i) ∘ (D (b i)).mark ∘ f i
  have hnear : ∀ᶠ i in p, ∀ t ∈ Metric.ball z (1/4), f i t ∈ Metric.closedBall s δ ∧
      AnalyticAt ℂ (k i) t ∧ ‖k i t‖ ≤ M := by
    filter_upwards [hs z,hb.eventually he,(hg z) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hz))]
      with i hi hi' hz'
    intro t ht
    have h₁ := hi t ht
    have h₂ : f i t ∈ Metric.closedBall s δ := by
      have h' : dist (f i z) s < δ/2 := hz'
      exact (dist_triangle _ (f i z) _).trans (by linarith only [h₁.2,h'])
    exact ⟨h₂,h₁.1.2 _ (hi' _ h₂).1,(hi' _ h₂).2.2⟩
  have hlim (t : ℂ) (ht : t ∈ Metric.ball z (1/4)) : g t ∈ Metric.closedBall s δ :=
    Metric.isClosed_closedBall.mem_of_tendsto (hg t) (hnear.mono fun _ h => (h t ht).1)
  have hF (t : ℂ) (ht : t ∈ Metric.ball z (1/4)) : Tendsto (fun i => k i t) p (𝓝 (F t)) :=
    (he.self_of_nhds _ (hlim t ht)).2.1.tendsto.comp (hb.prodMk_nhds (hg t))
  have hh : ∀ᶠ i in p, ∀ t ∈ Metric.ball z (1/4), AnalyticAt ℂ (k i) t ∧ ‖k i t‖ ≤ M :=
    hnear.mono fun _ h t ht => (h t ht).2
  obtain ⟨ha,hd,_⟩ := bounded_disk_limit hh hF
  have h₀ : (D a).mark (g z) ∈ (e a).source :=
    (he.self_of_nhds _ (hlim z (Metric.mem_ball_self (by norm_num)))).1.1
  refine ⟨ha,hd,?_,?_⟩
  · have hc : ContinuousAt ((D a).mark.symm ∘ (e a).symm ∘ F) z :=
      (D a).mark.symm.continuous.continuousAt.comp
        (((e a).continuousAt_symm ((e a).map_source h₀)).comp (f := F) ha.continuousAt)
    apply hc.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds z (show (0 : ℝ) < 1/4 by norm_num)] with t ht
    have ht' := (he.self_of_nhds _ (hlim t ht)).1.1
    simp only [F,Function.comp_apply,(e a).left_inv ht',Homeomorph.symm_apply_apply]
  · intro t ht y hy
    have hs' : y ∈ Metric.closedBall s δ := by
      apply Metric.isClosed_closedBall.mem_of_tendsto hy
      filter_upwards [hnear,ht (Metric.ball_mem_nhds z (show (0:ℝ)<1/4 by norm_num))] with i hi ht'
      exact (hi _ ht').1
    have h₁ : Tendsto (fun i => k i (t i)) p (𝓝 (e a ((D a).mark y))) :=
      (he.self_of_nhds _ hs').2.1.tendsto.comp (hb.prodMk_nhds hy)
    exact (D a).mark.injective ((e a).injOn (he.self_of_nhds _ hs').1.1 h₀
      (tendsto_nhds_unique h₁ (near_limit hh hF ht)))

end Brody
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end
