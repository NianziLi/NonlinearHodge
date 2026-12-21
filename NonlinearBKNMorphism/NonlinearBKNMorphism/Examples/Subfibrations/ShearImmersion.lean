import NonlinearBKNMorphism.Examples.Subfibrations.ConjugateShear
import Mathlib.Geometry.Manifold.Immersion

/-!
# The real immersion in Remark 5.13

A real-linear change of coordinates on the target puts the map
in the global normal form of a coordinate inclusion.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subexamples.ConjugateShear

open Complex Manifold
open scoped Manifold ContDiff ComplexConjugate

local notation "U" => ℂ × ℂ
local notation "X" => ℂ × (ℂ × ℂ)
local notation "IU" => 𝓘(ℝ,U)
local notation "IX" => 𝓘(ℝ,X)

attribute [local instance] ambientCharts ambientManifold

def shearEquiv : ((U) × ℂ) ≃L[ℝ] (X) where
  toFun x := (x.1.1,x.1.2 + conj x.1.1,x.2)
  invFun y := ((y.1,y.2.1 - conj y.1),y.2.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp;abel
  map_smul' a x := by simp [Complex.real_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem isImmersion : IsImmersion IU IX ∞ u := by
  refine ⟨ℂ,inferInstance,inferInstance,?_⟩
  intro x
  refine IsImmersionAtOfComplement.mk_of_charts shearEquiv (chartAt (U) x) (chartAt (X) (u x))
    (mem_chart_source _ _) (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _)
    (IsManifold.chart_mem_maximalAtlas _) ?_ ?_
  · intro y _
    exact ⟨Set.mem_univ _,Set.mem_univ _⟩
  intro y _
  rfl

theorem embedding : Topology.IsEmbedding u := by
  let r := fun y : X => (shearEquiv.symm y).1
  have h : Function.LeftInverse r u :=
    fun x => congrArg Prod.fst (shearEquiv.symm_apply_apply (x,0))
  exact h.isEmbedding (continuous_fst.comp shearEquiv.symm.continuous) smooth.continuous

end NonlinearBKNMorphism.Subexamples.ConjugateShear
