import NonlinearBKNMorphism.Geometry.Correspondence.OrbitGenerator
import NonlinearBKNMorphism.Geometry.Correspondence.OrbitPotential
import NonlinearBKNMorphism.Analysis.Vanishing.LocalPullback

/-!
# The pullback equation along a complex orbit

The time component of the pullback is evaluation on the generator at the
current orbit point. The common local potential identifies its spatial
antiholomorphic derivative with the time derivative of the spatial form.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open NonlinearHodge.PaperGeometry SuspendedMetric.Kahler
open NzLean.NonlinearHarmonicMetrics.Definition520
open Vanishing.Scalar Coupling.Global Filter Set
open scoped Topology Manifold ContDiff

universe u
attribute [local instance] covectorReal covectorTower covectorManifold

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K) (v : L.G.Lie)

local notation "E" => L.Y.model
local notation "M" => L.Y.carrier

/-- The orbit family in a preferred chart of its initial point. -/
def flowParameter (p : M) (z : ℂ × E) : M :=
  flow L v z.1 ((chartAt E p).symm z.2)

/-- Joint holomorphy for all complex times and all initial points in the chart. -/
theorem flow_joint_chart (p : M) :
    MDifferentiableOn 𝓘(ℂ, ℂ × E) 𝓘(ℂ, E) (flowParameter L v p)
      (Prod.snd ⁻¹' (chartAt E p).target) := by
  have hg : Differentiable ℂ
      (L.G.coord ∘ (fun z : ℂ × E => L.G.param 1 (z.1 • v))) :=
    (L.G.param_diff 1).comp (differentiable_fst.smul_const v)
  apply L.act_on_parameters ((chartAt E p).open_target.preimage continuous_snd)
    hg.differentiableOn (y := fun z => (chartAt E p).symm z.2)
  intro z hz
  have h := (mdifferentiable_chart (I := 𝓘(ℂ, E)) p).symm.mdifferentiableAt hz
  exact (h.comp z (ContinuousLinearMap.snd ℂ ℂ E).differentiableAt.mdifferentiableAt).mdifferentiableWithinAt

theorem flow_joint_holomorphic :
    MDifferentiable (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, E)
      (fun z : ℂ × M => flow L v z.1 z.2) := by
  rintro ⟨t, y⟩
  let q := chartAt E y
  let i (z : ℂ × M) := (z.1, q z.2)
  have hy : y ∈ q.source := mem_chart_source _ _
  have hq : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) q y :=
    (mdifferentiable_chart y).mdifferentiableAt hy
  have hi : MDifferentiableAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ, ℂ × E) i (t, y) :=
    mdifferentiableAt_fst.prodMk_space (hq.comp _ mdifferentiableAt_snd)
  have hd := (flow_joint_chart L v y).mdifferentiableAt
    ((q.open_target.preimage continuous_snd).mem_nhds
      (show i (t, y) ∈ Prod.snd ⁻¹' q.target from q.map_source hy))
  apply (hd.comp _ hi).congr_of_eventuallyEq
  filter_upwards [(continuousAt_snd (p := (t, y))).eventually (q.open_source.eventually_mem hy)]
    with z hz using congrArg (flow L v z.1) (q.left_inv hz).symm

theorem flow_parameter_germ (p : M) (t : ℂ) {x : E} (hx : x ∈ (chartAt E p).target) :
    ∀ᶠ z in 𝓝 (t, x), MDifferentiableAt 𝓘(ℂ, ℂ × E) 𝓘(ℂ, E) (flowParameter L v p) z := by
  have ho : IsOpen ((Prod.snd : ℂ × E → E) ⁻¹' (chartAt E p).target) :=
    (chartAt E p).open_target.preimage continuous_snd
  filter_upwards [ho.eventually_mem (show (t, x) ∈ _ from hx)] with z hz
  exact (flow_joint_chart L v p).mdifferentiableAt (ho.mem_nhds hz)

/-- The real unit time derivative is the infinitesimal generator in
the tangent model at the point reached at time `t`. -/
theorem flow_time_vector (t : ℂ) (y : M) :
    D ℂ E (fun s => flow L v s y) t 1 =
      field L v (flow L v t y) (chartAt E (flow L v t y) (flow L v t y)) := by
  let u := flow L v t y
  have hr := ((Subfibrations.smooth_of_complex
    (Subfibrations.holomorphic_smooth (flow_holomorphic L v y))) t).mdifferentiableAt (by simp)
  have h := flow_chart_deriv L v u y t (mem_chart_source E u)
  unfold D mfderiv
  rw [ite_eq_left hr]
  change fderivWithin ℝ (fun s => chartAt E u (flow L v s y)) (range (id : ℂ → ℂ)) t 1 = _
  rw [range_id, fderivWithin_univ, (h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact one_smul ℂ _

variable (α : L.Y.carrier → L.Y.model →L[ℝ] ℂ)

/-- Time coefficient of the orbit pullback. -/
def orbitCoefficient (t : ℂ) (y : M) : ℂ :=
  α (flow L v t y) (field L v (flow L v t y) (chartAt E (flow L v t y) (flow L v t y)))

theorem orbitCoefficient_chart (p : M) (z : ℂ × E) :
    orbitCoefficient L v α z.1 ((chartAt E p).symm z.2) =
      orbitPullTime (Y := L.Y) α (flowParameter L v p) z :=
  congrArg (α (flowParameter L v p z)) (flow_time_vector L v z.1 ((chartAt E p).symm z.2)).symm

variable (hα : HasPotentials (Y := L.Y) α)
include hα

theorem orbitCoefficient_chart_smooth (p : M) (t : ℂ) {x : E} (hx : x ∈ (chartAt E p).target) :
    ContDiffAt ℝ ∞ (fun z : ℂ × E => orbitCoefficient L v α z.1 ((chartAt E p).symm z.2)) (t, x) := by
  exact (orbitPullTime_smooth hα (flow_parameter_germ L v p t hx)).congr_of_eventuallyEq
    (Eventually.of_forall (orbitCoefficient_chart L v α p))

theorem orbitCoefficient_smooth (t : ℂ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (orbitCoefficient L v α t) := by
  intro y
  let q := chartAt E y
  have hy : y ∈ q.source := mem_chart_source _ _
  have hq : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q y :=
    contMDiffOn_chart.contMDiffAt (q.open_source.mem_nhds hy)
  have hd : ContDiffAt ℝ ∞ (orbitCoefficient L v α t ∘ q.symm) (q y) :=
    (orbitCoefficient_chart_smooth L v α hα y t (q.map_source hy)).comp (q y)
      (contDiffAt_const.prodMk contDiffAt_id)
  apply (hd.contMDiffAt.comp y hq).congr_of_eventuallyEq
  filter_upwards [q.open_source.eventually_mem hy] with z hz
  exact congrArg (orbitCoefficient L v α t) (q.left_inv hz).symm

theorem flow_coordinatePull_smooth (p : M) (t : ℂ) {x : E} (hx : x ∈ (chartAt E p).target) :
    ContDiffAt ℝ ∞ (fun z : ℂ × E => coordinatePull α (flow L v z.1) p z.2) (t, x) :=
  orbitPullSpace_smooth hα (flow_parameter_germ L v p t hx)

theorem flow_coordinatePull_C1 (p : M) (t : ℂ) {x : E} (hx : x ∈ (chartAt E p).target) :
    ContDiffAt ℝ 1 (fun z : ℂ × E => coordinatePull α (flow L v z.1) p z.2) (t, x) :=
  (flow_coordinatePull_smooth L v α hα p t hx).of_le (by simp)

/-- The two antiholomorphic pullback derivatives agree on the actual
orbit family at every complex time. -/
theorem orbit_pull_equation (p : M) (t : ℂ) {x : E} (hx : x ∈ (chartAt E p).target) :
    barPart (fderiv ℝ (orbitCoefficient L v α t ∘ (chartAt E p).symm) x) =
      (2 : ℝ)⁻¹ • (fderiv ℝ (fun s => coordinatePull α (flow L v s) p x) t 1 +
        Complex.I • fderiv ℝ (fun s => coordinatePull α (flow L v s) p x) t Complex.I) := by
  have he : orbitCoefficient L v α t ∘ (chartAt E p).symm =
      fun y => orbitPullTime (Y := L.Y) α (flowParameter L v p) (t, y) :=
    funext fun y => orbitCoefficient_chart L v α p (t, y)
  rw [he]
  exact (orbit_pull_mixed hα (flow_parameter_germ L v p t hx)).symm

end NonlinearBKNMorphism.ProjectiveMonodromy
