import ComplexFiberBundle.Algebra.LieGroups.FiniteDerivedCoverKernel
import Batteries.Tactic.OpenPrivate

/-! The derived subgroup has actual local charts for its subspace topology.
The two inverse germs in an identity chart are restricted to open domains
of continuity and then translated through the subgroup. -/

noncomputable section
open Filter Function Set Topology
open scoped ContDiff Manifold Topology
open ComplexFiberBundle.Algebra.LieAlgebras
namespace ComplexFiberBundle.Algebra.LieGroups

set_option maxHeartbeats 2400000

private theorem atlasOfIdentityChart
    {D E : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [NormedAddCommGroup E] (d : IdentityChart D E)
    (hr : ∀ᶠ x in 𝓝 (1 : D), ContinuousAt d.read x)
    (hp : ∀ᶠ x in 𝓝 (0 : E), ContinuousAt d.pt x) :
    Nonempty (ChartedSpace E D) := by
  obtain ⟨U,hU,oU,h1⟩ := mem_nhds_iff.mp (hr.and d.pt_read)
  obtain ⟨V,hV,oV,h0⟩ := mem_nhds_iff.mp (hp.and d.read_pt)
  let c : OpenPartialHomeomorph D E := {
    toFun := d.read
    invFun := d.pt
    source := U ∩ d.read ⁻¹' V
    target := V ∩ d.pt ⁻¹' U
    map_source' := fun x hx => ⟨hx.2, by
      change d.pt (d.read x) ∈ U
      rw [(hU hx.1).2]
      exact hx.1⟩
    map_target' := fun x hx => ⟨hx.2, by
      change d.read (d.pt x) ∈ V
      rw [(hV hx.1).2]
      exact hx.1⟩
    left_inv' := fun x hx => (hU hx.1).2
    right_inv' := fun x hx => (hV hx.1).2
    continuousOn_toFun := fun x hx => (hU hx.1).1.continuousWithinAt
    continuousOn_invFun := fun x hx => (hV hx.1).1.continuousWithinAt
    open_source := isOpen_iff_mem_nhds.mpr fun x hx =>
      inter_mem (oU.mem_nhds hx.1) ((hU hx.1).1 (oV.mem_nhds hx.2))
    open_target := isOpen_iff_mem_nhds.mpr fun x hx =>
      inter_mem (oV.mem_nhds hx.1) ((hV hx.1).1 (oU.mem_nhds hx.2)) }
  have he : (1 : D) ∈ c.source := ⟨h1, show d.read 1 ∈ V by rwa [d.read_one]⟩
  let t := fun x : D => (Homeomorph.mulLeft x⁻¹).toOpenPartialHomeomorph.trans c
  refine ⟨⟨range t,t,?_,fun x => mem_range_self x⟩⟩
  intro x
  exact ⟨mem_univ _,show x⁻¹ * x ∈ c.source by rwa [inv_mul_cancel]⟩

open private pointMapContinuousNear from ComplexFiberBundle.Algebra.LieGroups.FiniteDerivedCoverKernel

/-- The adapted charts yield a topological atlas on the actual subgroup,
without presupposing a Lie structure or a universal cover on it. -/
theorem adaptedSubgroupAtlas
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace F G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {r : ℕ} {D : Subgroup G} {g : IdentityChart G ((Fin r → ℂ) × E)}
    {d : IdentityChart D E} (had : AdaptedSubgroupCharts F r D g d) :
    Nonempty (ChartedSpace E D) := by
  obtain ⟨_,_,_,hb,_,_,_,_,hproj,_,hpt,_⟩ := had
  refine atlasOfIdentityChart d ?_ (pointMapContinuousNear (F := F) D d hpt)
  let e := chartAt F (1 : G)
  let p : D → F := fun x => e (D.subtype x)
  let R : F → (Fin r → ℂ) × E := fun y => g.read (e.symm y)
  have he : ∀ᶠ x in 𝓝 (1 : D), D.subtype x ∈ e.source :=
    (continuous_subtype_val.tendsto (1 : D)).eventually
      (e.open_source.eventually_mem (mem_chart_source F (1 : G)))
  have hp : ∀ᶠ x in 𝓝 (1 : D), ContinuousAt p x :=
    he.mono fun x hx => (e.continuousAt hx).comp (continuous_subtype_val.continuousAt)
  have ht : Tendsto p (𝓝 1) (𝓝 (e 1)) := hp.self_of_nhds
  have hR : ContDiffAt ℂ 1 R (e 1) := hb.of_le le_top
  have hnear : ∀ᶠ y in 𝓝 (e 1), ContDiffAt ℂ 1 R y := by
    apply hR.eventually; simp
  obtain ⟨U,hU,ho,h1⟩ := mem_nhds_iff.mp (he.and hproj)
  filter_upwards [hp,ht.eventually hnear,ho.mem_nhds h1] with x hx hx' hxu
  apply (hx'.continuousAt.comp hx).snd.congr
  filter_upwards [ho.mem_nhds hxu] with y hy
  change (g.read (e.symm (e (D.subtype y)))).2 = d.read y
  rw [e.left_inv (hU hy).1,(hU hy).2]

end ComplexFiberBundle.Algebra.LieGroups
end
