import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

variable {X : Type*} [TopologicalSpace X] [Nonempty X]
    {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]

/-- Solve the correction equation in the supremum norm. The use of a
fixed contraction factor allows a common time interval for all sources. -/
theorem boundedCorrection (R : (X → F) → X → F)
    (hR : ∀ u : X →ᵇ F, Continuous (R u) ∧ ∀ p, ‖R u p‖ ≤ ‖u‖ / 2)
    (hsub : ∀ u v : X →ᵇ F, R (u - v) = R u - R v) (g : X →ᵇ F) :
    ∃ u : X →ᵇ F, (∀ p, u p + R u p = g p) ∧ ‖u‖ ≤ 2 * ‖g‖ ∧
      ∀ v : X →ᵇ F, (∀ p, v p + R v p = g p) → v = u := by
  let B (u : X →ᵇ F) := BoundedContinuousFunction.ofNormedAddCommGroup
    (R u) (hR u).1 (‖u‖ / 2) (hR u).2
  let J (u : X →ᵇ F) := g - B u
  have hJ : ContractingWith ⟨1/2,by norm_num⟩ J := by
    refine ⟨by change (⟨1/2,by norm_num⟩ : ℝ≥0) < 1; exact_mod_cast (show (1:ℝ)/2 < 1 by norm_num),?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro u v
    unfold J
    rw [dist_sub_left,dist_eq_norm,dist_eq_norm]
    refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun p => ?_
    have hh := (hR (u-v)).2 p
    rw [FunLike.coe_sub,hsub,Pi.sub_apply] at hh
    change ‖R u p - R v p‖ ≤ 1/2 * ‖u-v‖
    linarith
  let u := ContractingWith.fixedPoint J hJ
  have hu : g - B u = u := hJ.fixedPoint_isFixedPt
  have h : u + B u = g := (sub_eq_iff_eq_add.mp hu).symm
  refine ⟨u,fun p => congrArg (fun v : X →ᵇ F => v p) h,?_,?_⟩
  · have hb : ‖B u‖ ≤ ‖u‖ / 2 := BoundedContinuousFunction.norm_le_of_nonempty.mpr (hR u).2
    have hh := norm_sub_le g (B u)
    rw [hu] at hh
    linarith
  · intro v hv
    have hv' : v + B v = g := by
      ext p
      exact hv p
    exact hJ.fixedPoint_unique (sub_eq_iff_eq_add.mpr hv'.symm)

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
