import NonlinearBKNMorphism.Algebra.LieTheory.CartanProductDifferentialRank
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

open private logOne oneTarget expMinus expNat expContinuous
  from NonlinearBKNMorphism.Algebra.LieTheory.CartanProductDifferentialRank

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- A right derivative at the identity lies in the actual exponential
Lie algebra of a compact subgroup. Use positive subdivisions for the
right derivative and inversion for negative times. -/
theorem subgroupRightVelocity {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    (c : ExpChart G E) (K : Subgroup G) (hK : IsCompact (K : Set G)) (f : ℝ → G)
    (h₀ : f 0 = 1) (ht : Tendsto f (𝓝[Icc 0 1] 0) (𝓝 1)) (hf : ∀ t, f t ∈ K)
    (v : E) (hd : HasDerivWithinAt (fun t : ℝ => c.exp.symm (f t)) v (Icc 0 1) 0) :
    v ∈ c.realLie K := by
  have pos (s : ℝ) (hs : 0 < s) : c.exp (s • v) ∈ K := by
    let d := fun n : ℕ => s * (n : ℝ)⁻¹
    have hlim : Tendsto d atTop (𝓝 0) := by
      have hrecip : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [d,mul_zero] using (tendsto_const_nhds (x := s)).mul hrecip
    have hn : Tendsto d atTop (𝓝[Icc 0 1 \ {0}] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hlim,?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℕ),hlim.eventually (gt_mem_nhds zero_lt_one)]
        with n hn hu
      have hp : 0 < d n := mul_pos hs (inv_pos.mpr (Nat.cast_pos.mpr hn))
      exact ⟨⟨hp.le,hu.le⟩,hp.ne'⟩
    have hd' : Tendsto d atTop (𝓝[Icc 0 1] 0) :=
      hn.mono_right (nhdsWithin_mono 0 sdiff_subset)
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hd).comp hn
    have hv : Tendsto (fun n : ℕ => (n : ℝ) • c.exp.symm (f (d n))) atTop (𝓝 (s • v)) := by
      apply ((tendsto_const_nhds (x := s)).smul hslope).congr'
      refine Eventually.of_forall fun n => ?_
      simp only [Function.comp_def,slope_def_module,sub_zero,h₀,logOne,smul_smul]
      rw [show s * (d n)⁻¹ = (n : ℝ) by
        rw [show d n = s * (n : ℝ)⁻¹ from rfl,mul_inv,inv_inv,← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]]
    have hm := (ht.comp hd').eventually (c.exp.open_target.mem_nhds (oneTarget c))
    refine hK.isClosed.mem_of_tendsto (((expContinuous c).tendsto (s • v)).comp hv) ?_
    filter_upwards [hm] with n h
    change c.exp ((n : ℝ) • c.exp.symm (f (d n))) ∈ K
    change f (d n) ∈ c.exp.target at h
    rw [expNat,c.exp.right_inv h]
    exact K.pow_mem (hf _) _
  intro t
  rcases lt_trichotomy t 0 with h|rfl|h
  · have hm := K.inv_mem (pos (-t) (neg_pos.mpr h))
    rwa [neg_smul,expMinus,inv_inv] at hm
  · rw [zero_smul,c.exp_zero]
    exact K.one_mem
  · exact pos t h

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
