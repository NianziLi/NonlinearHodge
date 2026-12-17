import Mathlib
import ComplexFiberBundle.Geometry.HodgeVariation.BlockSection
noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {G E P S ι κ η Z F : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {H : Charts G Z η} {e : η} {A : Atlas P E S G ι}
    {U : Set (Coord n)} {c : Coord n → κ → OpenPartialHomeomorph S ℂ}
    {u : Coord n → FixedTensor ι E Z}

/-- Change the real principal chart in the differential of a section
using the fixed pair's tensor law at the given parameter. -/
theorem section_of_one_chart {i : ι} {g : ℂ × Coord n → E} {y : ℂ × Coord n}
    (hf : fixedPair A H e F (u y.2)) (hi : g y ∈ (A.c i).target)
    (hs : ContDiffAt ℝ ∞ g y)
    (hj : ∀ w, fderiv ℝ g y (Complex.I • w) =
      (u y.2).J i (g y) (fderiv ℝ g y w)) :
    SectionAt A u ((A.c i).symm ∘ g) y := by
  refine ⟨((A.c i).symm.continuousAt hi).comp hs.continuousAt,?_⟩
  intro j hh
  let T := (A.c j) ∘ (A.c i).symm
  have ht : ContDiffAt ℝ ∞ T (g y) := A.change i j _ hi hh
  refine ⟨ht.comp y hs,?_⟩
  intro w
  have he := congrArg Prod.snd
    (hf.1.transition 0 (mem_univ _) i j _ hi hh (0,fderiv ℝ g y w))
  change fderiv ℝ (T ∘ g) y (Complex.I • w) =
    (u y.2).J j (T (g y)) (fderiv ℝ (T ∘ g) y w)
  rw [fderiv_comp y (ht.differentiableAt (by simp)) (hs.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hj]
  simp only [total,tangentChange,map_zero,zero_add] at he
  exact he

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
end
