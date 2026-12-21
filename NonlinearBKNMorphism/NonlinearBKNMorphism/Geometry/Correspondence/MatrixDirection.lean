import NonlinearBKNMorphism.Geometry.Correspondence.ProjectiveHamiltonian

/-!
# Hamiltonian functions on the real matrix Lie algebra

Differentiating inverse matrix coordinates gives a real tangent
velocity with the same sign as the fundamental vector field. The
Hamiltonian for this single velocity works at every fiber point.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
open NonlinearBKNMorphism.Graphs.Suspension
open NonlinearBKNMorphism.Graphs.Suspension.PathCover

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u z
attribute [local instance] structureAction PathCover.realModel PathCover.realTower PathCover.realManifold

variable {K : KahlerBase.{u}} {L : ReductiveOfKahlerType K}
    {H : Subgroup L.G.Points} {form : SuspendedMetric.Tensor L.Y}
    {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace H] [ChartedSpace Z H]

local notation "M" => (Slot L.G.n → ℂ)
local notation "V" => L.Y.model
local notation "Y" => L.Y.carrier

theorem HamiltonianDirections.fundamental_moment (h : HamiltonianDirections L H form)
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,M) ∞ (fun k : H => L.G.coord k.val)) (a : Z) :
    ∃ f : Y → ℝ, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ f ∧
      ∀ y (w : V), Global.D V ℝ f y w = -(form.eval (y,fundamental H Z V y a,w)).im := by
  let u := Global.D Z M (inverseCoord L H) 1 a
  have hu : L.G.Tangent H u := by
    obtain ⟨c,hc,hd⟩ := exists_curve_of_deriv
      ((inverseCoord_smooth (Z := Z) L H hH).mdifferentiable (by simp) 1) a
    exact ⟨fun t => (c t).val⁻¹,by simp [hc],fun t => H.inv_mem (c t).property,hd⟩
  let v : L.G.Lie := ⟨u,L.G.tangent_ambient H hu⟩
  obtain ⟨f,hf,he⟩ := h v hu
  refine ⟨f,hf,fun y w => ?_⟩
  rw [he,field_eq_fundamental L H hH v a rfl]

end NonlinearBKNMorphism.ProjectiveMonodromy

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric

open ReductiveGroup Global ProjectiveMonodromy

universe u
attribute [local instance] structureAction tensorAction realModel realTower realManifold
attribute [local instance] MatrixModel.topology MatrixModel.atlas groupTopology groupCharts

variable {K : KahlerBase.{u}} {L : ReductiveOfKahlerType K} (m : MatrixMetric L)

local notation "V" => L.Y.model
local notation "Y" => L.Y.carrier

theorem direction_moment (h : HamiltonianDirections L m.group m.form) (a : m.algebra) :
    ∃ f : Y → ℝ, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ f ∧
      ∀ y (w : V), D V ℝ f y w = -(m.form.eval (y,fundamental m.group m.algebra V y a,w)).im := by
  let _ := MatrixModel.complexLie.{u} L.G
  exact h.fundamental_moment ((real_smooth (MatrixModel.coordinates.{u} L.G)).comp m.inclusion) a

theorem preserves (k : m.group) (y : Y) (v w : V) :
    (m.form.eval (k • y,D V V (fun t : Y => k • t) y v,
      D V V (fun t : Y => k • t) y w)).im = (m.form.eval (y,v,w)).im := by
  have hk : k.val ∈ metricStabilizer L.G L.Y L.action m.form := by
    rw [← sameStabilizer]
    exact k.property
  change (m.form.eval (k.val • y,D V V (fun t : Y => k.val • t) y v,
    D V V (fun t : Y => k.val • t) y w)).im = _
  rw [action_real,action_real]
  exact congrArg Complex.im (hk y v w)

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.MatrixMetric
