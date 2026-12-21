import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorSections
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The frame atlas of an arbitrary smooth complex vector bundle

Start with a Mathlib bundle whose fibers are allowed to be different
types. Smoothness of the real transition matrices implies smoothness of
the complex matrices by a linear left inverse of scalar restriction.
-/

noncomputable section

open Filter Bundle
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.ClassicalBundles.Vector

namespace Native

set_option maxHeartbeats 650000

variable (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
  {S : Type*} [TopologicalSpace S] [ChartedSpace B S]
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (E : S → Type*) [∀ s, AddCommGroup (E s)] [∀ s, Module ℂ (E s)]
  [∀ s, Module ℝ (E s)] [∀ s, TopologicalSpace (E s)]
  [TopologicalSpace (TotalSpace V E)] [FiberBundle V E]
  [VectorBundle ℂ V E] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ,B)]

private theorem change_smooth (i j : S) :
    ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,V →L[ℂ] V) ∞
      (fun s => ((trivializationAt V E i).coordChangeL ℂ (trivializationAt V E j) s :
        V →L[ℂ] V))
      ((trivializationAt V E i).baseSet ∩ (trivializationAt V E j).baseSet) := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ
  have hi : Function.Injective R := by
    intro a b h
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v
  obtain ⟨L,hL⟩ := R.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  have hc := contMDiffOn_coordChangeL (IB := 𝓘(ℝ,B)) (n := ∞)
    (trivializationAt V E i) (trivializationAt V E j)
  apply ((contMDiff_iff_contDiff.mpr L.toContinuousLinearMap.contDiff).comp_contMDiffOn hc).congr
  intro s hs
  have e : ((trivializationAt V E i).coordChangeL ℝ (trivializationAt V E j) s :
      V →L[ℝ] V) = R ((trivializationAt V E i).coordChangeL ℂ (trivializationAt V E j) s) := by
    apply ContinuousLinearMap.ext
    intro v
    change (trivializationAt V E i).coordChangeL ℝ (trivializationAt V E j) s v =
      (trivializationAt V E i).coordChangeL ℂ (trivializationAt V E j) s v
    rw [Trivialization.coordChangeL_apply _ _ hs,Trivialization.coordChangeL_apply _ _ hs]
  dsimp only [Function.comp_apply]
  rw [e]
  exact (LinearMap.congr_fun hL _).symm

/-- The atlas of the given bundle. No global frame is chosen. -/
def atlas : Atlas B S V S where
  baseSet i := (trivializationAt V E i).baseSet
  isOpen_baseSet i := (trivializationAt V E i).open_baseSet
  indexAt := id
  mem_baseSet_at := FiberBundle.mem_baseSet_trivializationAt V E
  coordChange i j s :=
    ((trivializationAt V E i).coordChangeL ℂ (trivializationAt V E j) s).toContinuousLinearMap
  continuousOn_coordChange i j := (change_smooth B V E i j).continuousOn
  smooth := change_smooth B V E
  coordChange_self i s hi v := by
    change (trivializationAt V E i).coordChangeL ℂ (trivializationAt V E i) s v = v
    rw [Trivialization.coe_coordChangeL _ _ ⟨hi,hi⟩,LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
  coordChange_comp i j k s h v := by
    change (trivializationAt V E j).coordChangeL ℂ (trivializationAt V E k) s
      ((trivializationAt V E i).coordChangeL ℂ (trivializationAt V E j) s v) =
        (trivializationAt V E i).coordChangeL ℂ (trivializationAt V E k) s v
    rw [Trivialization.coe_coordChangeL _ _ ⟨h.1.2,h.2⟩,
      Trivialization.coe_coordChangeL _ _ h.1,Trivialization.coe_coordChangeL _ _ ⟨h.1.1,h.2⟩,
      LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
      LinearEquiv.trans_apply]

/-- Preferred coordinates for actual dependent sections. -/
def components (u : ∀ s, E s) (s : S) := VectorBundle.continuousLinearEquivAt ℂ V E s (u s)

theorem smooth_iff (u : ∀ s, E s) :
    (atlas B V E).Smooth (components V E u) ↔
      ContMDiff 𝓘(ℝ,B) (𝓘(ℝ,B).prod 𝓘(ℝ,V)) ∞ (fun s => TotalSpace.mk' V s (u s)) := by
  have h (s : S) :
      ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B × V) ∞ ((atlas B V E).graph (components V E u)) s ↔
      ContMDiffAt 𝓘(ℝ,B) (𝓘(ℝ,B).prod 𝓘(ℝ,V)) ∞ (fun t => TotalSpace.mk' V t (u t)) s := by
    rw [(atlas B V E).smooth_at_iff ((atlas B V E).mem_baseSet_at s),
      Bundle.contMDiffAt_section_iff]
    apply Filter.EventuallyEq.contMDiffAt_iff
    filter_upwards [(trivializationAt V E s).open_baseSet.eventually_mem
      (FiberBundle.mem_baseSet_trivializationAt V E s)] with t ht
    change (trivializationAt V E t).coordChangeL ℂ (trivializationAt V E s) t
      ((trivializationAt V E t).linearEquivAt ℂ t
        (FiberBundle.mem_baseSet_trivializationAt V E t) (u t)) = _
    rw [Trivialization.coe_coordChangeL _ _
      ⟨FiberBundle.mem_baseSet_trivializationAt V E t,ht⟩,
      LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    rfl
  exact forall_congr' h

end Native
end NonlinearBKNMorphism.ClassicalBundles.Vector
