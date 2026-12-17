import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameModels
import ComplexFiberBundle.Geometry.HodgeVariation.FamilyTypeFrames

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
set_option maxHeartbeats 2400000

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open Metric
open scoped Classical

variable {j : CurveAtlas S κ} {k : κ} {i : ι}

variable [FiniteDimensional ℂ Z]

namespace FramedAtlas
variable (U : FramedAtlas A j H u) (pr : Principal A D H)
  (hc : ComplexSemisimple H e) (hu : fixedPair A H e F u)

include pr hc hu in
theorem frame_smooth (hz : z ∈ (j.e k).target) (hi : U.σ k z ∈ (A.c i).source) :
    ContDiffAt ℝ ∞ (A.c i ∘ U.σ k) z := by
  have := total_finite pr hc hi
  obtain ⟨C,_⟩ := hu.1.coordinates 0 (Set.mem_univ _) i _ ((A.c i).map_source hi)
  have := adapted_complete C
  refine BundleTypes.inFrame_smooth (c := j.e k) ?_ hu hi
  filter_upwards [(j.e k).open_target.mem_nhds hz] with w hw
  exact ⟨_,(U.frame k w hw).1⟩

include pr hc hu in
theorem eval_smooth (hv : fixedPair A H e F v) (hz : z ∈ (j.e k).target)
    (hi : U.σ k z ∈ (A.c i).source) :
    ContDiffAt ℝ ∞ (fun w => evalAt A (U.σ k) i w v) z := by
  have hs := U.frame_smooth pr hc hu hz hi
  have hf := (hv.1.smooth 0 (Set.mem_univ _) i _ ((A.c i).map_source hi)).2.2
  have hp : ContDiffAt ℝ ∞ (fun w => ((0 : Fin 0 → ℂ),(A.c i ∘ U.σ k) w)) z :=
    contDiffAt_const.prodMk hs
  exact (hf.comp z hp).clm_apply ((hs.fderiv_right (by simp)).clm_apply contDiffAt_const)
end FramedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
