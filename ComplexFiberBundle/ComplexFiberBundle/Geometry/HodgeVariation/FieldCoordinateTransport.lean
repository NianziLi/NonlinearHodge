import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalFrameOverlap
import ComplexFiberBundle.Geometry.HodgeVariation.TensorPointValues

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open TensorJet FramedJet BundleTypes

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace Atlas

variable {P E S G ι : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Atlas P E S G ι)

/-- Carry a tangent vector at p from chart i to chart j. -/
def carry (i j : ι) (p : P) (v : E) :=
  fderiv ℝ (A.c j ∘ (A.c i).symm) (A.c i p) v

theorem carry_self {i : ι} {p : P} (hi : p ∈ (A.c i).source) (v : E) :
    A.carry i i p v = v := by
  have eq : (A.c i ∘ (A.c i).symm) =ᶠ[𝓝 (A.c i p)] id := by
    filter_upwards [(A.c i).open_target.mem_nhds ((A.c i).map_source hi)] with y hy
    exact (A.c i).right_inv hy
  rw [carry,eq.fderiv_eq,fderiv_id]
  rfl

theorem carry_comp {i j k : ι} {p : P}
    (hi : p ∈ (A.c i).source) (hj : p ∈ (A.c j).source) (hk : p ∈ (A.c k).source)
    (v : E) : A.carry j k p (A.carry i j p v) = A.carry i k p v := by
  let f := A.c j ∘ (A.c i).symm
  let g := A.c k ∘ (A.c j).symm
  have h1 : f (A.c i p) = A.c j p := by simp only [f,Function.comp_apply,(A.c i).left_inv hi]
  have h2 := (A.c i).map_source hi
  have df : DifferentiableAt ℝ f (A.c i p) :=
    (A.change i j _ h2 (by rwa [(A.c i).left_inv hi])).differentiableAt (by simp)
  have dg : DifferentiableAt ℝ g (f (A.c i p)) := by
    rw [h1]
    exact (A.change j k _ ((A.c j).map_source hj)
      (by rwa [(A.c j).left_inv hj])).differentiableAt (by simp)
  have eq : (g ∘ f) =ᶠ[𝓝 (A.c i p)] (A.c k ∘ (A.c i).symm) := by
    have hm : (A.c i).symm (A.c i p) ∈ (A.c j).source := by rwa [(A.c i).left_inv hi]
    filter_upwards [((A.c i).symm.continuousAt h2).eventually
      ((A.c j).open_source.eventually_mem hm)] with y hy
    simp only [g,f,Function.comp_apply,(A.c j).left_inv hy]
  have e := fderiv_comp (A.c i p) dg df
  rw [eq.fderiv_eq,h1] at e
  exact DFunLike.congr_fun e.symm v

theorem tr_source {i : ι} {p : P} (hi : p ∈ (A.c i).source) (g : G) :
    A.R g p ∈ (A.c (A.tr i g)).source := by
  have hy : A.c i p ∈ (A.c (A.tr i g)).target := by rw [A.tr_target]; exact (A.c i).map_source hi
  have h := (A.c (A.tr i g)).map_target hy
  rwa [A.tr_inv i g _ ((A.c i).map_source hi),(A.c i).left_inv hi] at h

theorem tr_coord {i : ι} {p : P} (hi : p ∈ (A.c i).source) (g : G) :
    A.c (A.tr i g) (A.R g p) = A.c i p := by
  have hy : A.c i p ∈ (A.c (A.tr i g)).target := by rw [A.tr_target]; exact (A.c i).map_source hi
  have h := (A.c (A.tr i g)).right_inv hy
  rwa [A.tr_inv i g _ ((A.c i).map_source hi),(A.c i).left_inv hi] at h

/-- Simultaneously translating both charts and the point preserves
the coordinate change on its whole germ. -/
theorem carry_translate {i j : ι} {p : P}
    (hi : p ∈ (A.c i).source) (hj : p ∈ (A.c j).source) (g : G) (v : E) :
    A.carry (A.tr i g) (A.tr j g) (A.R g p) v = A.carry i j p v := by
  have hs := (A.c i).map_source hi
  have hm : (A.c i).symm (A.c i p) ∈ (A.c j).source := by rwa [(A.c i).left_inv hi]
  have eq : (A.c (A.tr j g) ∘ (A.c (A.tr i g)).symm) =ᶠ[𝓝 (A.c i p)]
      (A.c j ∘ (A.c i).symm) := by
    filter_upwards [(A.c i).open_target.mem_nhds hs,((A.c i).symm.continuousAt hs).eventually
      ((A.c j).open_source.eventually_mem hm)] with y hy hy'
    rw [Function.comp_apply,A.tr_inv _ _ _ hy,A.tr_coord hy']
    rfl
  rw [carry,carry,A.tr_coord hi,eq.fderiv_eq]

end Atlas

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
