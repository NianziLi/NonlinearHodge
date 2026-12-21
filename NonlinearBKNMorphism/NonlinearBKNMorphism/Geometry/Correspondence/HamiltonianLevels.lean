import NonlinearBKNMorphism.Geometry.Correspondence.MomentLevels
import NonlinearBKNMorphism.Geometry.Correspondence.PullMomentPlane
import NonlinearBKNMorphism.Geometry.Correspondence.GeneratorLinearization
import NonlinearBKNMorphism.Geometry.Correspondence.FundamentalOrbit
import NonlinearBKNMorphism.Geometry.Correspondence.ProjectiveMonodromy

/-!
# Exactness from a compact Hamiltonian generator

The auxiliary form in the moment equation can vary from chart to chart.
A smooth closed one-form vanishing at the zeros of the field has a
global primitive normalized on the whole minimum set.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy
open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set Coupling.Global
open scoped Manifold Topology ContDiff

universe u

attribute [local instance] projRealModel projRealTower underlying
variable {K : KahlerBase.{u}} {L : ReductiveOfKahlerType K}
local notation "E" => L.Y.model
local notation "Y" => L.Y.carrier

def MomentCharts (v : L.G.Lie) (f : Y → ℝ) : Prop :=
  ∀ p : Y, let e := chartAt E p; ∃ Ω : E → E →L[ℝ] E →L[ℝ] ℝ,
      ContDiffAt ℝ 2 (f ∘ e.symm) (e p) ∧ DifferentiableAt ℝ Ω (e p) ∧
      (∀ᶠ x in 𝓝 (e p), fderiv ℝ (f ∘ e.symm) x = Ω x (field L v p x)) ∧
      (∀ u, Ω (e p) u = 0 → u = 0) ∧
      (∀ u w, Ω (e p) (Complex.I • u) (Complex.I • w) = Ω (e p) u w)

variable {v : L.G.Lie} {f : L.Y.carrier → ℝ}
variable (h : MomentCharts (L := L) v f)
    {H : Subgroup L.G.Points} (hk : L.G.CompactRealForm (H : Set L.G.Points))
    (hv : L.G.Tangent (H : Set L.G.Points) v.val)

include h

theorem MomentCharts.zero_of_min {p : Y} (hp : p ∈ minima f) :
    field L v p (chartAt E p p) = 0 := by
  obtain ⟨Ω,_,_,heq,hnd,_⟩ := h p
  have hm : IsLocalMin (f ∘ (chartAt E p).symm) (chartAt E p p) :=
    (minima_of_chart f (chartAt E p) (mem_chart_source E p)).mp hp
  exact hnd _ (heq.self_of_nhds.symm.trans hm.fderiv_eq_zero)

include hk hv

theorem MomentCharts.levels (p : Y) : BottomOrLower E f p := by
  let e := chartAt E p
  have hp : p ∈ e.source := mem_chart_source E p
  obtain ⟨Ω,hf,hΩ,heq,hnd,hJ⟩ := h p
  by_cases hz : field L v p (e p) = 0
  · obtain ⟨d,hd,_,h₀,_,ha,hb,hx,_⟩ :=
      linearized_field L v H hk hv p (e p) (e.map_source hp) hz
    have h₁ : ContDiffAt ℂ 2 d (e p) :=
      (ha.contDiffAt (d.open_source.mem_nhds hd)).of_le (by simp)
    have h₂ : ContDiffAt ℂ 2 d.symm 0 := by
      rw [← h₀]
      exact (hb.contDiffAt (d.open_target.mem_nhds (d.map_source hd))).of_le (by simp)
    have ht := pull_moment_form hf hΩ heq hnd hJ hd h₀ h₁ h₂
      (Eventually.mono (d.open_source.mem_nhds hd) hx)
    let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    refine bottom_of_linear (e.trans d) ⟨hp,hd⟩ h₀ ?_ ht
    change ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) 1 (e.symm ∘ d.symm) (d (e p))
    have hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 1 e.symm e.target := contMDiffOn_chart_symm
    have hm : d.symm (d (e p)) ∈ e.target := by rw [d.left_inv hd]; exact e.map_source hp
    apply (hi.contMDiffAt (e.open_target.mem_nhds hm)).comp
    rw [h₀]
    exact ((h₂.restrict_scalars ℝ).of_le (m := 1) (by norm_num)).contMDiffAt
  · apply bottom_of_regular e hp (hf.of_le (by norm_num))
    exact fun he => hz (hnd _ (heq.self_of_nhds.symm.trans he))

theorem MomentCharts.exact [CompactSpace Y] {η : Y → E →L[ℝ] ℝ}
    (hf : Continuous f) (hη : Primitive.ClosedOne η)
    (hz : ∀ p : Y, field L v p (chartAt E p p) = 0 → η p = 0) :
    ∃ g : Y → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ g ∧
      (∀ x, D E ℝ g x = η x) ∧ ∀ x ∈ minima f, g x = 0 :=
  exact_of_levels hη hf (h.levels hk hv) (fun p hp => hz p (h.zero_of_min hp))

end NonlinearBKNMorphism.ProjectiveMonodromy
