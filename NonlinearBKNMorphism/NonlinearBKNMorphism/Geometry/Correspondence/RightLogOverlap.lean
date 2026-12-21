import NonlinearBKNMorphism.Geometry.Correspondence.RightLog
import NonlinearBKNMorphism.Geometry.Correspondence.GroupAdjoint

/-!
# Holomorphic overlap functions in a flat principal atlas

A fixed change of trivialization conjugates the right logarithmic
derivative. The antilinear part also pulls back along the holomorphic
change of base coordinates. These two transformations suffice to glue
the local solutions of the same principal Dolbeault operator.
-/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault

open Filter Set NonlinearHodge.PaperGeometry
open NzLean.Algebra.RealFormDifferentialExtension
open ComplexFiberBundle.Geometry.HarmonicMetrics
open scoped Manifold ContDiff Topology

universe u

variable (G : ComplexManifold.{u}) [Group G.carrier]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] [LieGroup 𝓘(ℝ,G.model) ∞ G.carrier]

local notation "W" => chartAt G.model (1 : G.carrier)
local notation "𝓥" => 𝓘(ℂ,G.model)
local notation "𝓡" => 𝓘(ℝ,G.model)

omit [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [LieGroup 𝓘(ℝ,G.model) ∞ G.carrier] in
private theorem conjugate_coord_diff (c : G.carrier) :
    DifferentiableAt ℂ (coordMap G.model G.model (conjugateBy c)) (W 1) := by
  let F := fun z => c * (W).symm z * c⁻¹
  have hw : ContMDiffOn 𝓥 𝓥 ∞ (W).symm (W).target := contMDiffOn_chart_symm
  have hs := hw.contMDiffAt ((W).open_target.mem_nhds ((W).map_source (mem_chart_source _ _)))
  have hf : ContMDiffAt 𝓥 𝓥 ∞ F (W 1) :=
    (contMDiffAt_const.mul hs).mul contMDiffAt_const
  have hx : F (W 1) ∈ (W).source := by
    simp only [F,(W).left_inv (mem_chart_source _ _),mul_one,mul_inv_cancel]
    exact mem_chart_source _ _
  have hc : ContMDiffOn 𝓥 𝓥 ∞ W (W).source := contMDiffOn_chart
  exact (contMDiffAt_iff_contDiffAt.mp
    ((hc.contMDiffAt ((W).open_source.mem_nhds hx)).comp _ hf)).differentiableAt (by simp)

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {x : E} {g k : E → G.carrier}

local notation "𝓔" => 𝓘(ℝ,E)

theorem right_log_const_mul (c : G.carrier) (hk : ContMDiffAt 𝓔 𝓡 ∞ k x) (v : E) :
    barD (fun y => W ((c * k y) * (c * k x)⁻¹)) x v =
      localAd G c (barD (fun y => W (k y * (k x)⁻¹)) x v) := by
  let r := fun y => W (k y * (k x)⁻¹)
  let F := coordMap G.model G.model (conjugateBy c)
  have h₀ : r x = W 1 := by simp [r]
  have hd : DifferentiableAt ℂ F (r x) := by
    rw [h₀]
    exact conjugate_coord_diff G c
  have hv : ContMDiffAt 𝓔 𝓡 ∞ (fun y => k y * (k x)⁻¹) x := hk.mul contMDiffAt_const
  have hm : k x * (k x)⁻¹ ∈ (W).source := by
    rw [mul_inv_cancel]
    exact mem_chart_source _ _
  have eq : (fun y => W ((c * k y) * (c * k x)⁻¹)) =ᶠ[𝓝 x] F ∘ r := by
    filter_upwards [hv.continuousAt.eventually ((W).open_source.eventually_mem hm)] with y hy
    change _ = W (c * (W).symm (W (k y * (k x)⁻¹)) * c⁻¹)
    rw [(W).left_inv hy,mul_inv_rev]
    simp only [mul_assoc]
  have hb := barD_holomorphic_comp hd ((right_log_smooth hk).differentiableAt (by simp)) v
  rw [h₀] at hb
  exact (barD_congr eq v).trans hb

theorem right_log_transition_const (c : G.carrier) (hg : ContMDiffAt 𝓔 𝓡 ∞ g x)
    (hk : ContMDiffAt 𝓔 𝓡 ∞ k x)
    (he : ∀ v, barD (fun y => W (g y * (g x)⁻¹)) x v =
      localAd G c (barD (fun y => W (k y * (k x)⁻¹)) x v)) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓥 (fun y => (g y)⁻¹ * c * k y) x := by
  have hc : ContMDiffAt 𝓔 𝓡 ∞ (fun y => c * k y) x := contMDiffAt_const.mul hk
  simp only [mul_assoc]
  exact right_log_transition hg hc (fun v => (he v).trans (right_log_const_mul G c hk v).symm)

variable [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]

theorem right_log_transition_comp (c : G.carrier) {f : E → B} {b : B → G.carrier}
    (hg : ContMDiffAt 𝓔 𝓡 ∞ g x) (hb : ContMDiffAt 𝓘(ℝ,B) 𝓡 ∞ b (f x))
    (hf : ContDiffAt ℂ ∞ f x)
    (he : ∀ v, barD (fun y => W (g y * (g x)⁻¹)) x v =
      localAd G c (barD (fun z => W (b z * (b (f x))⁻¹)) (f x) (fderiv ℝ f x v))) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓥 (fun y => (g y)⁻¹ * c * b (f y)) x := by
  have hbc : ContMDiffAt 𝓔 𝓡 ∞ (fun y => b (f y)) x :=
    hb.comp x (contMDiffAt_iff_contDiffAt.mpr (hf.restrict_scalars ℝ))
  refine right_log_transition_const G c hg hbc (fun v => ?_)
  rw [right_log_comp hb (hf.differentiableAt (by simp)) v]
  exact he v

end NonlinearBKNMorphism.Dolbeault
