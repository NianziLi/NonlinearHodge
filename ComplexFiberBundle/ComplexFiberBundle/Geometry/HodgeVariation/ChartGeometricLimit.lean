import ComplexFiberBundle.Geometry.HodgeVariation.ChartL2Limit
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Analysis.SpecificLimits.Normed
open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- The definition is pointwise on the whole plane. On each compact
subset it agrees almost everywhere with the sum in the corresponding
Hilbert space. -/
private def pointLimit (u : ℕ → ℂ → ℂ) (z : ℂ) : ℂ :=
  (∑' n, (u (n+1) z - u n z)) + u 0 z

private theorem scalar_limit (μ : Measure ℂ) (u : ℕ → ℂ → ℂ)
    (hu : ∀ n, MemLp (u n) 2 μ)
    {C : ℝ} (hd : ∀ n, lpNorm (u (n+1) - u n) 2 μ ≤ C * (1/2:ℝ)^n) :
    MemLp (pointLimit u) 2 μ ∧
      Tendsto (fun n => lpNorm (u n - pointLimit u) 2 μ) atTop (𝓝 0) := by
  let F (n : ℕ) := (hu n).toLp (u n)
  let D (n : ℕ) := F (n+1) - F n
  have hs : Summable (fun n => ‖D n‖) := by
    have h := (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left C
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h
    change ‖((hu (n+1)).sub (hu n)).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    exact hd n
  let G := (∑' n, D n) + F 0
  have he : ∀ᵐ z ∂μ, ∀ n, D n z = u (n+1) z - u n z :=
    ae_all_iff.mpr fun n => ((hu (n+1)).sub (hu n)).coeFn_toLp
  have ht : ⇑(∑' n, D n) =ᵐ[μ] fun z => ∑' n, D n z :=
    Lp.coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hs)
  have hg : ⇑G =ᵐ[μ] pointLimit u := by
    filter_upwards [Lp.coeFn_add (∑' n, D n) (F 0),ht,he,(hu 0).coeFn_toLp] with z hz h₁ h₂ h₃
    refine hz.trans (congrArg₂ (· + ·) ?_ h₃)
    exact h₁.trans (tsum_congr h₂)
  have hm : MemLp (pointLimit u) 2 μ := MemLp.ae_eq hg (Lp.memLp G)
  have hG : hm.toLp _ = G := Lp.ext (hm.coeFn_toLp.trans hg.symm)
  have hv : Tendsto F atTop (𝓝 G) := by
    have h := hs.of_norm.hasSum.tendsto_sum_nat.add_const (F 0)
    simpa only [D,Finset.sum_range_sub,sub_add_cancel] using h
  refine ⟨hm,?_⟩
  rw [← hG] at hv
  apply (tendsto_iff_norm_sub_tendsto_zero.mp hv).congr'
  exact Eventually.of_forall fun n => Lp.norm_toLp _ ((hu n).sub hm)

private theorem sum_limit {ι : Type*} [Fintype ι] (μ : Measure ℂ)
    (u : ι → ℕ → ℂ → ℂ) (g : ι → ℂ → ℂ) (a : ι → ℂ)
    (hu : ∀ r n, MemLp (u r n) 2 μ)
    (hg : ∀ r, MemLp (g r) 2 μ ∧
      Tendsto (fun n => lpNorm (u r n - g r) 2 μ) atTop (𝓝 0)) :
    MemLp (fun z => ∑ r, a r • g r z) 2 μ ∧
      Tendsto (fun n => lpNorm (fun z => (∑ r, a r • u r n z) - ∑ r, a r • g r z) 2 μ)
        atTop (𝓝 0) := by
  refine ⟨memLp_finsetSum Finset.univ (f := fun r => a r • g r)
    (fun r _ => (hg r).1.const_smul _),?_⟩
  let d (r : ι) (n : ℕ) := a r • (u r n - g r)
  have hd (r : ι) (n : ℕ) : MemLp (d r n) 2 μ :=
    ((hu r n).sub (hg r).1).const_smul _
  have hv (r : ι) : Tendsto (fun n => lpNorm (d r n) 2 μ) atTop (𝓝 0) := by
    simpa only [d,lpNorm_const_smul,mul_zero] using
      ((hg r).2.const_mul (‖a r‖₊ : ℝ))
  have ht : Tendsto (fun n => ∑ r, lpNorm (d r n) 2 μ) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun r _ => hv r))
  refine squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) ht
  have he : (fun z => (∑ r, a r • u r n z) - ∑ r, a r • g r z) = ∑ r, d r n := by
    ext z
    simp only [Finset.sum_apply,d,Pi.smul_apply,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib]
  rw [he]
  exact lpNorm_sum_le (fun r _ => hd r n) (by norm_num)

/-- Geometric decay of the successive differences in each basis
coordinate on every compact subset yields a single local square-
integrable limit, with convergence in every linear coordinate. -/
theorem chart_limit_of_geometric {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (U : Set ℂ) (hU : IsOpen U) (f : ℕ → ℂ → L)
    (hf : ∀ n, ∀ l : L →ₗ[ℂ] ℂ, ContinuousOn (fun z => l (f n z)) U)
    (hd : ∀ K, IsCompact K → K ⊆ U → ∀ r, ∃ C : ℝ, 0 < C ∧ ∀ n,
      lpNorm (fun z => (Module.finBasis ℂ L).coord r (f (n+1) z - f n z))
        2 (volume.restrict K) ≤ C * (1/2:ℝ)^n) :
    ∃ g : ℂ → L, ChartL2Limit U f g := by
  let b := Module.finBasis ℂ L
  let u (r : Fin (Module.finrank ℂ L)) (n : ℕ) (z : ℂ) := b.coord r (f n z)
  let v (r : Fin (Module.finrank ℂ L)) := pointLimit (u r)
  let g (z : ℂ) := ∑ r, v r z • b r
  refine ⟨g,?_⟩
  intro K hK hKU l
  let μ := volume.restrict K
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hu (r : Fin (Module.finrank ℂ L)) (n : ℕ) : MemLp (u r n) 2 μ := by
    have hc : ContinuousOn (u r n) K := fun z hz =>
      ((hf n (b.coord r)).continuousAt (hU.mem_nhds (hKU hz))).continuousWithinAt
    obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hc
    exact MemLp.of_bound (hc.aestronglyMeasurable hK.measurableSet) M
      ((ae_restrict_mem hK.measurableSet).mono hM)
  have hv (r : Fin (Module.finrank ℂ L)) : MemLp (v r) 2 μ ∧
      Tendsto (fun n => lpNorm (u r n - v r) 2 μ) atTop (𝓝 0) := by
    obtain ⟨C,_,hC⟩ := hd K hK hKU r
    refine scalar_limit μ (u r) (hu r) (C := C) (fun n => ?_)
    simpa only [map_sub] using! hC n
  have hg (z : ℂ) : l (g z) = ∑ r, l (b r) • v r z := by
    simp only [g,map_sum,map_smul,smul_eq_mul,mul_comm]
  have hfn (n : ℕ) (z : ℂ) : l (f n z) = ∑ r, l (b r) • u r n z := by
    calc
      _ = l (∑ r, b.repr (f n z) r • b r) := congrArg l (b.sum_repr (f n z)).symm
      _ = _ := by simp only [u,Module.Basis.coord_apply,map_sum,map_smul,smul_eq_mul,mul_comm]
  change MemLp (fun z => l (g z)) 2 μ ∧ _
  simp only [hfn,hg]
  exact sum_limit μ u v (fun r => l (b r)) hu hv

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
