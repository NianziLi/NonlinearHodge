import NonlinearBKNMorphism.Geometry.Correspondence.MomentChart
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianLevels

/-!
# Exactness for the reference Kähler action

The reduction supplies the moment and the compact real form supplies the
linearizing coordinates. The closed covector need not come from the form
defining the reduction.
-/

noncomputable section

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Graphs.Suspension.PathCover
open Filter Set
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u z
attribute [local instance] structureAction tensorAction realModel realTower realManifold
open NonlinearBKNMorphism.ProjectiveMonodromy

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
    (form : SuspendedMetric.Tensor L.Y)
    (H : PathCover K → L.G.Points ⧸ stabilizer L form)

@[instance_reducible] private def exactQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance exactAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  exactQuotient _

local notation "M" => (Slot L.G.n → ℂ)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "K₀" => stabilizer L form

namespace ReductionData

variable {L form H} {eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p}
    {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [FiniteDimensional ℝ Z] [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)] [CompactSpace (stabilizer L form)]
    (R : ReductionData L form H eqv (Z := Z))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace L.G.Points] [ChartedSpace E L.G.Points]
    [IsManifold 𝓘(ℂ,E) 1 L.G.Points]


variable [CompactSpace L.Y.carrier]

include R in
theorem exact_of_fixed (h : SuspendedMetric.Kahler L.Y form)
    (hr : L.G.CompactRealForm (metricStabilizer L.G L.Y L.action form))
    (hcoord : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,M) L.G.coord)
    (hH : ContMDiff 𝓘(ℝ,Z) 𝓘(ℝ,E) ∞ (fun k : K₀ => k.val))
    (v : L.G.Lie) (hv : L.G.Tangent (metricStabilizer L.G L.Y L.action form) v.val)
    {η : L.Y.carrier → L.Y.model →L[ℝ] ℝ} (hη : NonlinearBKNMorphism.Primitive.ClosedOne η)
    (hz : ∀ p : Y, field L v p (chartAt V p p) = 0 → η p = 0) :
    ∃ g : Y → ℝ, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ g ∧ ∀ p, D V ℝ g p = η p := by
  obtain ⟨f,hf,hc⟩ := R.exists_moment_chart (E := E) h hcoord hH v hv
  have hm : MomentCharts (L := L) v f := hc
  rw [← sameStabilizer L form] at hr hv
  obtain ⟨g,hg,he,_⟩ := hm.exact hr hv hf.continuous hη hz
  exact ⟨g,hg,he⟩

end ReductionData

end NonlinearBKNMorphism.Graphs.Suspension.PathCover
