import NonlinearBKNMorphism.Geometry.HodgeVariation.PotentialDerivatives
import NonlinearBKNMorphism.Geometry.HodgeVariation.AnalyticMarkingRigidity
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

namespace ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature

open SurfaceMarking

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (h : ComplexAtlas X)

local notation "c" => chartAt ℂ

/-- The preferred charts form a compatible complex atlas. -/
def charts : CurveAtlas X X where
  e := chartAt ℂ
  cover x := ⟨x,mem_chart_source _ _⟩
  compatible i j x hi hj := (h i j x hi hj).differentiableAt

def SmoothPotential (u : X → ℝ) (x : X) : Prop :=
  ∀ᶠ z in 𝓝 (c x x), ContDiffAt ℝ ∞ (u ∘ (c x).symm) z

def Density (D : X → ℂ → ℂ) : Prop :=
  AreaLaw (charts h) D ∧ ∀ i z, z ∈ (c i).target → ContDiffAt ℝ ∞ (D i) z

include h in
theorem potential_chart {u : X → ℝ} {x : X} (hu : SmoothPotential u x)
    (i : X) (hi : x ∈ (c i).source) :
    ∀ᶠ z in 𝓝 (c i x), ContDiffAt ℝ ∞ (u ∘ (c i).symm) z := by
  let t := c x ∘ (c i).symm
  have ht : AnalyticAt ℂ t (c i x) := h i x x hi (mem_chart_source _ _)
  have e : t (c i x) = c x x := congrArg (c x) ((c i).left_inv hi)
  have hm : (c i).symm (c i x) ∈ (c x).source := by
    rw [(c i).left_inv hi]; exact mem_chart_source _ _
  have he : u ∘ (c i).symm =ᶠ[𝓝 (c i x)] (u ∘ (c x).symm) ∘ t := by
    filter_upwards [(c i).symm.continuousAt ((c i).map_source hi)
      ((c x).open_source.mem_nhds hm)] with z hz
    exact congrArg u ((c x).left_inv hz).symm
  have hw := ht.continuousAt.eventually (show ∀ᶠ z in 𝓝 (t (c i x)),
      ContDiffAt ℝ ∞ (u ∘ (c x).symm) z by rw [e]; exact hu)
  filter_upwards [hw,he.eventuallyEq_nhds,ht.eventually_analyticAt] with z hz hez htz
  exact (hz.comp z (htz.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq hez

include h in
theorem chart_smooth {u : X → ℝ} (i : X) {z : ℂ} (hz : z ∈ (c i).target)
    (hu : SmoothPotential u ((c i).symm z)) :
    ContDiffAt ℝ ∞ (u ∘ (c i).symm) z := by
  have hs := (potential_chart h hu i ((c i).map_target hz)).self_of_nhds
  rwa [(c i).right_inv hz] at hs

include h in
theorem potential_law {u : X → ℝ} {x : X} (hu : SmoothPotential u x)
    {i k : X} (hi : x ∈ (c i).source) (hk : x ∈ (c k).source) :
    del (u ∘ (c i).symm) (c i x) =
      (charts h).jac i k x * del (u ∘ (c k).symm) (c k x) ∧
    lap (u ∘ (c i).symm) (c i x) =
      ((charts h).jac i k x * conj ((charts h).jac i k x)) * lap (u ∘ (c k).symm) (c k x) := by
  let t := c k ∘ (c i).symm
  have ht : AnalyticAt ℂ t (c i x) := h i k x hi hk
  have e : t (c i x) = c k x := congrArg (c k) ((c i).left_inv hi)
  have hm : (c i).symm (c i x) ∈ (c k).source := by rw [(c i).left_inv hi]; exact hk
  have he : u ∘ (c i).symm =ᶠ[𝓝 (c i x)] (u ∘ (c k).symm) ∘ t := by
    filter_upwards [(c i).symm.continuousAt ((c i).map_source hi)
      ((c k).open_source.mem_nhds hm)] with z hz
    exact congrArg u ((c k).left_inv hz).symm
  have hf := potential_chart h hu k hk
  rw [← e] at hf
  rw [del_congr he,lap_congr he,del_change ht.differentiableAt hf.self_of_nhds,
    lap_change ht hf,e]
  exact ⟨rfl,rfl⟩

variable [T2Space X] [CompactSpace X]
    {A : Type*} (U : AtlasPartition (charts h) A)

theorem global_lap_stokes {u : X → ℝ} (hu : ∀ x, SmoothPotential u x) :
    let D := fun i => lap (u ∘ (c i).symm)
    Density h D ∧ atlasIntegral U D = 0 := by
  intro D
  have hs (i : X) (z : ℂ) (hz : z ∈ (c i).target) :=
    smooth_del (chart_smooth h i hz (hu _))
  refine ⟨⟨fun i k x hi hk => (potential_law h (hu x) hi hk).2,
    fun i z hz => smooth_lap (chart_smooth h i hz (hu _))⟩,?_⟩
  exact atlasIntegral_stokes U (fun i => del (u ∘ (c i).symm)) D hs
    (fun i k x hi hk => (potential_law h (hu x) hi hk).1) (fun _ _ _ => rfl)

end ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature
end
