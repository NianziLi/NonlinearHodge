import ComplexFiberBundle.Geometry.HodgeVariation.SliceMarkMotion

noncomputable section
open Metric Filter Set
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product.SliceMotion
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {U X ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [TopologicalSpace X] [T2Space X] {j : CurveAtlas X ι}

private theorem image_in_chart (e : OpenPartialHomeomorph X ℂ)
    {z : ℂ} {r : ℝ} (hr : closedBall z r ⊆ e.target)
    {S : Set X} (hS : IsPreconnected S)
    (hm : (S ∩ e.source).Nonempty)
    (h : ∀ p ∈ S, e p ∈ ball z r) : S ⊆ e.source := by
  let V := e.source ∩ e ⁻¹' ball z r
  let K := e.symm '' closedBall z r
  have hv : IsOpen V := e.isOpen_inter_preimage isOpen_ball
  have hk : IsClosed K :=
    ((isCompact_closedBall z r).image_of_continuousOn (e.symm.continuousOn.mono hr)).isClosed
  have hsub : V ⊆ K := by
    intro x hx
    exact ⟨e x,ball_subset_closedBall hx.2,e.left_inv hx.1⟩
  have hu : S ⊆ V ∪ Kᶜ := by
    intro x hx
    by_cases h₀ : x ∈ e.source
    · exact Or.inl ⟨h₀,h x hx⟩
    right
    rintro ⟨y,hy,rfl⟩
    exact h₀ (e.map_target (hr hy))
  obtain ⟨x,hx,hx'⟩ := hm
  have hs := hS.subset_left_of_subset_union hv hk.isOpen_compl
    (disjoint_compl_right.mono_left hsub) hu ⟨x,hx,hx',h x hx⟩
  exact hs.trans inter_subset_left


theorem joint_chart (m : SliceMotion j U) (h : ∀ᶠ y in 𝓝 0, Continuous (m.α y))
    {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target) :
    ContinuousAt (fun p : U × ℂ => m.α p.1 ((j.e i).symm p.2)) (0,z) := by
  let e := j.e i
  let g : U × ℂ → X := fun p => m.α p.1 (e.symm p.2)
  have h₀ : g (0,z) = e.symm z := m.init _
  have ht : Tendsto (m.localMap i) (𝓝 (0,z)) (𝓝 z) := by
    have hs : ContinuousAt (m.localMap i) (0,z) := (m.sm i z hz).continuousAt
    have hu := hs.tendsto
    rw [m.base i z hz] at hu
    exact hu
  obtain ⟨r,hr,hc⟩ := nhds_basis_closedBall.mem_iff.mp (e.open_target.mem_nhds hz)
  have he : m.localMap i ⁻¹' ball z r ∈ 𝓝 ((0:U),z) := ht (ball_mem_nhds _ hr)
  rw [nhds_prod_eq] at he
  obtain ⟨V,hV,W,hW,hVW⟩ := Filter.mem_prod_iff.mp he
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp (inter_mem hW (e.open_target.mem_nhds hz))
  have hcenter : ∀ᶠ y in 𝓝 0, m.α y (e.symm z) ∈ e.source :=
    (m.cont _).eventually (e.open_source.eventually_mem (by
      dsimp
      rw [m.init]
      exact e.map_target hz))
  have has : ∀ᶠ p in 𝓝 ((0:U),z), g p ∈ e.source := by
    filter_upwards [continuousAt_fst.eventually h,continuousAt_fst.eventually hcenter,
      continuousAt_fst.eventually (eventually_mem_set.mpr hV),
      continuousAt_snd.eventually (eventually_mem_set.mpr (ball_mem_nhds z hδ))] with p hp hc₀ hy hw
    let F := fun w => m.α p.1 (e.symm w)
    have H : ContinuousOn F (ball z δ) :=
      hp.comp_continuousOn (e.symm.continuousOn.mono (fun _ hw => (hB hw).2))
    have hS := (convex_ball z δ).isPreconnected.image F H
    apply image_in_chart e hc hS ⟨F z, ⟨z,mem_ball_self hδ,rfl⟩,hc₀⟩ ?_
      (show g p ∈ F '' ball z δ from ⟨p.2,hw,rfl⟩)
    rintro _ ⟨w,hw',rfl⟩
    exact hVW (show (p.1,w) ∈ V ×ˢ W from ⟨hy,(hB hw').1⟩)
  change Tendsto g _ (𝓝 (g (0,z)))
  rw [h₀]
  apply ((e.symm.continuousAt hz).tendsto.comp ht).congr'
  filter_upwards [has] with p hp
  exact e.left_inv hp

/-- The parameter and point vary jointly in the original surface. -/
theorem joint_continuous (m : SliceMotion j U)
    (h : ∀ᶠ y in 𝓝 0, Continuous (m.α y)) (x : X) :
    ContinuousAt (fun p : U × X => m.α p.1 p.2) (0,x) := by
  obtain ⟨i,hi⟩ := j.cover x
  have h₁ : ContinuousAt (fun p : U × X => (p.1,j.e i p.2)) (0,x) :=
    continuousAt_fst.prodMk (((j.e i).continuousAt hi).comp continuousAt_snd)
  apply ((m.joint_chart h ((j.e i).map_source hi)).comp (f := fun p : U × X => (p.1,j.e i p.2)) h₁).congr
  filter_upwards [continuousAt_snd.eventually ((j.e i).open_source.eventually_mem hi)] with p hp
  simp only [Function.comp_apply,(j.e i).left_inv hp]

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product.SliceMotion
