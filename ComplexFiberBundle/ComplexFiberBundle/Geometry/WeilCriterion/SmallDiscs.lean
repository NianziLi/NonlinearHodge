import ComplexFiberBundle.Geometry.WeilCriterion.ConvexDisc
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
noncomputable section
open Set Filter Topology Metric
open scoped Manifold
namespace ComplexFiberBundle.Geometry.WeilCriterion
set_option maxHeartbeats 2400000
local notation "IC" => 𝓘(ℂ, ℂ)
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Disc
abbrev Coord (S : Type) [TopologicalSpace S] := OpenPartialHomeomorph S ℂ
def patch (a : Coord S) (r : ℝ) : Set S := a.source ∩ a ⁻¹' ball 0 r

omit [ChartedSpace ℂ S] in
theorem patch_open (a : Coord S) (r : ℝ) : IsOpen (patch a r) :=
  a.isOpen_inter_preimage isOpen_ball

variable {x : S} {a b : Coord S}

omit [ChartedSpace ℂ S] in
theorem shrinks (hx : x ∈ a.source) (hz : a x = 0) {U : Set S} (h : U ∈ 𝓝 x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), patch a r ⊆ U := by
  have h0 : (0 : ℂ) ∈ a.target := hz ▸ a.map_source hx
  have h1 : a.symm 0 = x := by rw [← hz,a.left_inv hx]
  have h2 : a.symm ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
    a.symm.continuousAt h0 (show U ∈ 𝓝 (a.symm 0) by rwa [h1])
  obtain ⟨R,hR,hU⟩ := Metric.mem_nhds_iff.mp h2
  filter_upwards [(eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds] with r hr
  rintro y ⟨hy,hm⟩
  have hh : a.symm (a y) ∈ U := hU (ball_subset_ball hr.le hm)
  rwa [a.left_inv hy] at hh

theorem transition (ha : a.MDifferentiable IC IC) (hb : b.MDifferentiable IC IC) :
    DifferentiableOn ℂ (a ∘ b.symm) (b.symm.trans a).source := by
  rw [← mdifferentiableOn_iff_differentiableOn]
  exact ha.1.comp (hb.2.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)

theorem nonsingular (ha : a.MDifferentiable IC IC) (hb : b.MDifferentiable IC IC)
    (hx : x ∈ a.source) (hy : x ∈ b.source) :
    deriv (a ∘ b.symm) (b x) ≠ 0 := by
  have mem : b x ∈ (b.symm.trans a).source :=
    ⟨b.map_source hy, by change b.symm (b x) ∈ a.source; rwa [b.left_inv hy]⟩
  have U := (b.symm.trans a).open_source.mem_nhds mem
  have h₁ := ((transition ha hb).differentiableAt U).hasDerivAt
  have hm : (a ∘ b.symm) (b x) ∈ (a.symm.trans b).source :=
    (b.symm.trans a).map_source mem
  have h₂ := ((transition hb ha).differentiableAt
    ((a.symm.trans b).open_source.mem_nhds hm)).hasDerivAt
  have eq : id =ᶠ[𝓝 (b x)] (b ∘ a.symm) ∘ (a ∘ b.symm) := by
    filter_upwards [U] with z hz
    exact ((b.symm.trans a).left_inv hz).symm
  have hd := ((h₂.comp (b x) h₁).congr_of_eventuallyEq eq).deriv
  intro h
  simp [h] at hd

theorem patch_convex (ha : a.MDifferentiable IC IC) (hb : b.MDifferentiable IC IC)
    (hx : x ∈ a.source) (hz : a x = 0) (hy : x ∈ b.source) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), patch a r ⊆ b.source ∧ Convex ℝ (b '' patch a r) := by
  have mem : b x ∈ (b.symm.trans a).source :=
    ⟨b.map_source hy, by change b.symm (b x) ∈ a.source; rwa [b.left_inv hy]⟩
  obtain ⟨ε,hε,sub,cv⟩ := near_zero_convex (b.symm.trans a).open_source mem
    (transition ha hb) (by rw [Function.comp_apply,b.left_inv hy,hz]) (nonsingular ha hb hx hy)
  have hU : b.source ∩ b ⁻¹' ball (b x) ε ∈ 𝓝 x :=
    inter_mem (b.open_source.mem_nhds hy) (b.continuousAt hy (ball_mem_nhds _ hε))
  filter_upwards [shrinks hx hz hU, self_mem_nhdsWithin] with r hr hpos
  change (0 : ℝ) < r at hpos
  refine ⟨fun _ hw => (hr hw).1,?_⟩
  have eq : b '' patch a r = {z | z ∈ ball (b x) ε ∧ ‖(a ∘ b.symm) z‖ ^ 2 < r ^ 2} := by
    ext z
    constructor
    · rintro ⟨y,hm,rfl⟩
      refine ⟨(hr hm).2,?_⟩
      rw [Function.comp_apply,b.left_inv (hr hm).1]
      exact sq_lt_sq' (by linarith [norm_nonneg (a y)]) (mem_ball_zero_iff.mp hm.2)
    · rintro ⟨h1,h2⟩
      have hh := sub h1
      refine ⟨b.symm z,⟨hh.2,?_⟩, b.right_inv hh.1⟩
      change a (b.symm z) ∈ ball (0 : ℂ) r
      rw [mem_ball_zero_iff]
      change ‖a (b.symm z)‖ ^ 2 < r ^ 2 at h2
      nlinarith [norm_nonneg (a (b.symm z))]
  rw [eq]
  exact cv.convex_lt _

end Disc
end ComplexFiberBundle.Geometry.WeilCriterion
end
