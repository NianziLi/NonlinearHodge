import ComplexFiberBundle.Geometry.Mabuchi.BergmanMassComparison

noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000

variable {n : ℕ} {φ ψ : Coord n → ℝ} {δ : ℝ}

variable {T : Type*} {F : Filter T} {u : T → Coord n → ℝ}

/-- Uniform perturbations of the weights at any filter give convergence
of both the log kernel and the least mass. -/
theorem tendsto_uniform_weights
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in F, ∀ z, |φ z - u t z| ≤ ε) :
    Tendsto (fun t => logKernel (u t)) F (𝓝 (logKernel φ)) ∧
    Tendsto (fun t => leastMass (u t)) F (𝓝 (leastMass φ)) := by
  have hl : Tendsto (fun t => logKernel (u t)) F (𝓝 (logKernel φ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h (ε/2) (half_pos hε)] with t ht
    rw [Real.dist_eq,abs_sub_comm]
    exact (abs_logKernel_sub_le ht).trans_lt (half_lt_self hε)
  refine ⟨hl,?_⟩
  rcases (leastMass_nonnegative φ).eq_or_lt with hz|hp
  · apply (tendsto_const_nhds (x := leastMass φ) (f := F)).congr'
    filter_upwards [h 1 one_pos] with t ht
    have hu := (leastMass_perturb ht).1
    rw [← hz,mul_zero] at hu
    exact hz.symm.trans (le_antisymm (leastMass_nonnegative _) hu)
  have he (v : Coord n → ℝ) (hv : 0 < leastMass v) :
      Real.exp (-logKernel v) = leastMass v := by
    rw [logKernel,neg_neg,Real.exp_log hv]
  have hm : Tendsto (fun t => Real.exp (-logKernel (u t))) F
      (𝓝 (Real.exp (-logKernel φ))) := hl.neg.rexp
  rw [he φ hp] at hm
  apply hm.congr'
  filter_upwards [h 1 one_pos] with t ht
  exact he _ (leastMass_pos_of_perturb ht hp)

variable [TopologicalSpace T] {s : T}

/-- Continuity at each point of a parameter fiber gives uniform control
on any compact subset of the integration domain. -/
theorem uniform_weights_on_compact
    (hc : ∀ z, ContinuousAt (fun p : T × Coord n => u p.1 p.2) (s,z))
    {K : Set (Coord n)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 s, ∀ z ∈ K, |u s z - u t z| < ε := by
  let V := {p : T × Coord n | |u s p.2 - u p.1 p.2| < ε}
  have hsub : ({s} : Set T) ×ˢ K ⊆ interior V := by
    rintro ⟨t,z⟩ ⟨ht,_⟩
    change t = s at ht
    subst t
    have hm : ContinuousAt (fun p : T × Coord n => (s,p.2)) (s,z) :=
      continuousAt_const.prodMk_nhds continuousAt_snd
    have hs : ContinuousAt (fun p : T × Coord n => u s p.2) (s,z) :=
      ContinuousAt.comp (f := fun p : T × Coord n => (s,p.2)) (x := (s,z)) (hc z) hm
    apply mem_interior_iff_mem_nhds.mpr
    exact (hs.sub (hc z)).abs (gt_mem_nhds (by simpa only [sub_self,abs_zero] using hε :
      |u s z - u s z| < ε))
  obtain ⟨U,W,hU,_,hs,hW,huw⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior hsub
  filter_upwards [hU.mem_nhds (hs (mem_singleton s))] with t ht
  intro z hz
  exact interior_subset (huw (show (t,z) ∈ U ×ˢ W from ⟨ht,hW hz⟩))

/-- The compact set may depend on the desired accuracy. It suffices to
control the difference uniformly outside it for parameters close to s. -/
theorem continuousAt_of_uniform_tail
    (hc : ∀ z, ContinuousAt (fun p : T × Coord n => u p.1 p.2) (s,z))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ K : Set (Coord n), IsCompact K ∧
      ∀ᶠ t in 𝓝 s, ∀ z ∉ K, |u s z - u t z| ≤ ε) :
    ContinuousAt (fun t => logKernel (u t)) s ∧
    ContinuousAt (fun t => leastMass (u t)) s := by
  apply tendsto_uniform_weights (u := u) (φ := u s)
  intro ε hε
  obtain ⟨K,hK,ht⟩ := htail ε hε
  filter_upwards [uniform_weights_on_compact hc hK hε,ht] with t hi ho
  intro z
  by_cases hz : z ∈ K
  · exact (hi z hz).le
  exact ho z hz

/-- A jointly continuous family, fixed off a common compact set, has
continuous least mass and log kernel on the whole parameter space. -/
theorem continuous_of_compact_perturbation
    (hc : Continuous (fun p : T × Coord n => u p.1 p.2))
    {K : Set (Coord n)} (hK : IsCompact K)
    (he : ∀ s t z, z ∉ K → u s z = u t z) :
    Continuous (fun t => logKernel (u t)) ∧
    Continuous (fun t => leastMass (u t)) := by
  have h (s : T) : ContinuousAt (fun t => logKernel (u t)) s ∧
      ContinuousAt (fun t => leastMass (u t)) s := by
    apply continuousAt_of_uniform_tail (fun z => hc.continuousAt)
    intro ε hε
    refine ⟨K,hK,Eventually.of_forall fun t z hz => ?_⟩
    rw [he s t z hz,sub_self,abs_zero]
    exact hε.le
  exact ⟨continuous_iff_continuousAt.mpr fun s => (h s).1,
    continuous_iff_continuousAt.mpr fun s => (h s).2⟩

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
