import ComplexFiberBundle.Geometry.HodgeVariation.BlockComplexCharts

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open SurfaceMarking

variable {S X Y : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace Plane S] [ChartedSpace ℂ X] [ChartedSpace ℂ Y]

private theorem hol_of_centered (hX : ComplexAtlas X) (hY : ComplexAtlas Y)
    {k : X → Y} (hk : Continuous k)
    (hd : ∀ x, DifferentiableAt ℂ (chartAt ℂ (k x) ∘ k ∘ (chartAt ℂ x).symm)
      (chartAt ℂ x x)) : HolomorphicMap k := by
  intro x
  let c := chartAt ℂ x
  let d := chartAt ℂ (k x)
  have hc : x ∈ c.source := mem_chart_source _ _
  have he : k x ∈ d.source := mem_chart_source _ _
  have ht : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    simpa only [c.left_inv hc] using (c.symm.continuousAt (c.map_source hc)).tendsto
  apply analytic_near
  filter_upwards [c.open_target.eventually_mem (c.map_source hc),
    ((hk.tendsto x).comp ht).eventually (d.open_source.eventually_mem he)] with z hz hy
  let y := c.symm z
  have hx : y ∈ c.source := c.map_target hz
  have h₁ : DifferentiableAt ℂ (chartAt ℂ y ∘ c.symm) z := by
    have h := (hX x y y hx (mem_chart_source _ _)).differentiableAt
    rw [show chartAt ℂ x y = z from c.right_inv hz] at h
    exact h
  let u := chartAt ℂ (k y) ∘ k ∘ (chartAt ℂ y).symm
  have h₂ : DifferentiableAt ℂ u ((chartAt ℂ y ∘ c.symm) z) := hd y
  have h₃ : DifferentiableAt ℂ (d ∘ (chartAt ℂ (k y)).symm)
      (u ((chartAt ℂ y ∘ c.symm) z)) := by
    have ho : u ((chartAt ℂ y ∘ c.symm) z) = chartAt ℂ (k y) (k y) :=
      congrArg (chartAt ℂ (k y) ∘ k) ((chartAt ℂ y).left_inv (mem_chart_source _ _))
    rw [ho]
    exact (hY (k y) (k x) (k y) (mem_chart_source _ _) hy).differentiableAt
  have t : Tendsto c.symm (𝓝 z) (𝓝 y) := c.symm.continuousAt hz
  apply ((h₃.comp _ h₂).comp z h₁).congr_of_eventuallyEq
  filter_upwards [t.eventually ((chartAt ℂ y).open_source.eventually_mem (mem_chart_source _ _)),
    ((hk.tendsto y).comp t).eventually ((chartAt ℂ (k y)).open_source.eventually_mem
      (mem_chart_source _ _))] with w hw hw'
  change d (k (c.symm w)) = d ((chartAt ℂ (k y)).symm
    (chartAt ℂ (k y) (k ((chartAt ℂ y).symm (chartAt ℂ y (c.symm w))))))
  change k (c.symm w) ∈ (chartAt ℂ (k y)).source at hw'
  rw [(chartAt ℂ y).left_inv hw,(chartAt ℂ (k y)).left_inv hw']

/-- The differential of the marking in its centered surface charts
intertwines the prescribed tensor with multiplication by I. -/
def RealizesVertical (J : S → Plane →L[ℝ] Plane) (m : S ≃ₜ X) : Prop :=
  ∀ s : S, ∀ v : Plane,
    let f := chartAt ℂ (m s) ∘ m ∘ (chartAt Plane s).symm
    let z := chartAt Plane s s
    fderiv ℝ f z (J s v) = Complex.I • fderiv ℝ f z v

private def localMark (m : S ≃ₜ X) (s : S) : OpenPartialHomeomorph Plane ℂ :=
  (chartAt Plane s).symm.trans (m.toOpenPartialHomeomorph.trans (chartAt ℂ (m s)))

private theorem local_source (m : S ≃ₜ X) (s : S) :
    chartAt Plane s s ∈ (localMark m s).source ∧
    localMark m s (chartAt Plane s s) = chartAt ℂ (m s) (m s) := by
  constructor
  · refine ⟨(chartAt Plane s).map_source (mem_chart_source _ _),mem_univ _,?_⟩
    change m ((chartAt Plane s).symm (chartAt Plane s s)) ∈ (chartAt ℂ (m s)).source
    rw [(chartAt Plane s).left_inv (mem_chart_source _ _)]
    exact mem_chart_source _ _
  · exact congrArg (chartAt ℂ (m s) ∘ m) ((chartAt Plane s).left_inv (mem_chart_source _ _))

private theorem local_smooth (m : S ≃ₜ X) (s : S)
    (hm : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,ℂ) ∞ m) :
    ContDiffAt ℝ ∞ (localMark m s) (chartAt Plane s s) := by
  apply contDiffWithinAt_univ.mp
  have h := (contMDiffAt_iff.mp (hm s)).2
  simp only [modelWithCornersSelf_coe,range_id] at h
  exact h

private theorem local_inverse_smooth (m : S ≃ₜ X) (s : S)
    (hi : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Plane) ∞ m.symm) :
    ContDiffAt ℝ ∞ (localMark m s).symm (localMark m s (chartAt Plane s s)) := by
  rw [(local_source m s).2]
  have h := (contMDiffAt_iff.mp (hi (m s))).2
  rw [m.symm_apply_apply] at h
  apply contDiffWithinAt_univ.mp
  simp only [modelWithCornersSelf_coe,range_id] at h
  exact h

theorem hol_of_vertical {J : S → Plane →L[ℝ] Plane} {m : S ≃ₜ X} {n : S ≃ₜ Y}
    (hX : ComplexAtlas X) (hY : ComplexAtlas Y)
    (hm : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,ℂ) ∞ m)
    (hi : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Plane) ∞ m.symm)
    (hn : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,ℂ) ∞ n)
    (h₁ : RealizesVertical J m) (h₂ : RealizesVertical J n) :
    HolomorphicMap (m.symm.trans n) := by
  apply hol_of_centered hX hY (m.symm.trans n).continuous
  intro x
  obtain ⟨s,rfl⟩ := m.surjective x
  have hd := relative_transition (J := J s) (K := J s) (u := id)
    (localMark m s) (localMark n s) (local_source m s).1
    (local_smooth m s hm) (local_inverse_smooth m s hi)
    (local_smooth n s hn) differentiableAt_id (h₁ s) (h₂ s)
    (fun v => by rw [fderiv_id]; rfl)
  rw [(local_source m s).2] at hd
  have he : (m.symm.trans n) (m s) = n s := congrArg n (m.symm_apply_apply s)
  rw [he]
  apply hd.congr_of_eventuallyEq
  let c := chartAt ℂ (m s)
  let a := chartAt Plane s
  have h : m s ∈ c.source := mem_chart_source _ _
  have ht : Tendsto c.symm (𝓝 (c (m s))) (𝓝 (m s)) := by
    simpa only [c.left_inv h] using (c.symm.continuousAt (c.map_source h)).tendsto
  have hs : Tendsto (m.symm ∘ c.symm) (𝓝 (c (m s))) (𝓝 s) := by
    simpa only [m.symm_apply_apply] using (m.symm.continuous.tendsto _).comp ht
  filter_upwards [hs.eventually (a.open_source.eventually_mem (mem_chart_source _ _))] with z hz
  change chartAt ℂ (n s) (n (m.symm (c.symm z))) =
    chartAt ℂ (n s) (n (a.symm (a (m.symm (c.symm z)))))
  change m.symm (c.symm z) ∈ a.source at hz
  rw [a.left_inv hz]

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
