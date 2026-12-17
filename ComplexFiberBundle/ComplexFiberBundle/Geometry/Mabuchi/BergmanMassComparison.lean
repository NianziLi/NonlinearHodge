import ComplexFiberBundle.Geometry.Mabuchi.BergmanKernel

noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000

variable {n : ℕ} {φ ψ : Coord n → ℝ} {δ : ℝ}

/-- A one-sided comparison of weights suffices to transfer admissibility. -/
theorem wVol_le_exp_smul (h : ∀ z, φ z - ψ z ≤ δ) :
    wVol ψ ≤ ENNReal.ofReal (Real.exp δ) • wVol φ := by
  unfold wVol
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  refine Eventually.of_forall fun z => ?_
  simp only [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul (Real.exp_pos δ).le]
  apply ENNReal.ofReal_le_ofReal
  unfold weight
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [h z]

theorem HolUnit.compare {g : Coord n → ℂ} (hg : HolUnit φ g)
    (h : ∀ z, φ z - ψ z ≤ δ) :
    HolUnit ψ g ∧ mass ψ g ≤ Real.exp δ * mass φ g := by
  have hμ := wVol_le_exp_smul h
  refine ⟨⟨hg.1,hg.2.1.of_measure_le_smul ENNReal.ofReal_ne_top hμ,hg.2.2⟩,?_⟩
  have hi := (memLp_two_iff_integrable_sq_norm hg.1.continuous.aestronglyMeasurable).mp hg.2.1
  have ht := integral_mono_measure hμ (Eventually.of_forall (fun z => sq_nonneg ‖g z‖))
    (hi.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure,ENNReal.toReal_ofReal (Real.exp_pos δ).le,smul_eq_mul] at ht
  exact ht

theorem HolUnit.perturb {g : Coord n → ℂ} (hg : HolUnit φ g)
    (h : ∀ z, |φ z - ψ z| ≤ δ) : HolUnit ψ g :=
  (hg.compare (fun z => (abs_le.mp (h z)).2)).1

private theorem leastMass_zero_of_empty (h : ¬∃ g, HolUnit φ g) : leastMass φ = 0 := by
  have he : {g | HolUnit φ g} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (fun g hg => h ⟨g,hg⟩)
  simp [leastMass,he]

theorem holUnit_of_leastMass_pos (hp : 0 < leastMass φ) : ∃ g, HolUnit φ g :=
  Classical.byContradiction fun h => hp.ne' (leastMass_zero_of_empty h)

theorem leastMass_nonnegative (φ : Coord n → ℝ) : 0 ≤ leastMass φ := by
  by_cases he : ∃ g, HolUnit φ g
  · obtain ⟨g,hg⟩ := he
    refine le_csInf ⟨_,g,hg,rfl⟩ ?_
    rintro _ ⟨f,_,rfl⟩
    exact mass_nonneg _ _
  exact (leastMass_zero_of_empty he).symm.le

/-- Compare infima directly, without assuming either infimum is attained. -/
theorem leastMass_le_exp_mul (hex : ∃ g, HolUnit φ g) (h : ∀ z, φ z - ψ z ≤ δ) :
    leastMass ψ ≤ Real.exp δ * leastMass φ := by
  obtain ⟨g,hg⟩ := hex
  rw [mul_comm,← div_le_iff₀ (Real.exp_pos δ)]
  refine le_csInf ⟨_,g,hg,rfl⟩ ?_
  rintro _ ⟨f,hf,rfl⟩
  rw [div_le_iff₀ (Real.exp_pos δ),mul_comm]
  obtain ⟨hh,hm⟩ := HolUnit.compare hf h
  exact (leastMass_le hh).trans hm

theorem leastMass_perturb (h : ∀ z, |φ z - ψ z| ≤ δ) :
    leastMass ψ ≤ Real.exp δ * leastMass φ ∧
    leastMass φ ≤ Real.exp δ * leastMass ψ := by
  have hr (z) : |ψ z - φ z| ≤ δ := by rw [abs_sub_comm]; exact h z
  by_cases hex : ∃ g, HolUnit φ g
  · obtain ⟨g,hg⟩ := hex
    exact ⟨leastMass_le_exp_mul ⟨g,hg⟩ (fun z => (abs_le.mp (h z)).2),
      leastMass_le_exp_mul ⟨g,hg.perturb h⟩ (fun z => (abs_le.mp (hr z)).2)⟩
  have hy : ¬∃ g, HolUnit ψ g := by
    rintro ⟨g,hg⟩
    exact hex ⟨g,hg.perturb hr⟩
  simp [leastMass_zero_of_empty hex,leastMass_zero_of_empty hy]

theorem leastMass_pos_of_perturb (h : ∀ z, |φ z - ψ z| ≤ δ) (hp : 0 < leastMass φ) :
    0 < leastMass ψ :=
  pos_of_mul_pos_right (hp.trans_le (leastMass_perturb h).2) (Real.exp_pos δ).le

/-- The log kernel has Lipschitz constant one in the uniform distance.
For zero least mass both infima vanish and the totalized logs agree. -/
theorem abs_logKernel_sub_le (h : ∀ z, |φ z - ψ z| ≤ δ) :
    |logKernel φ - logKernel ψ| ≤ δ := by
  obtain ⟨hu,hv⟩ := leastMass_perturb h
  rcases (leastMass_nonnegative φ).eq_or_lt with hz|hp
  · rw [← hz,mul_zero] at hu
    have hy := le_antisymm hu (leastMass_nonnegative ψ)
    simpa only [logKernel,← hz,hy,sub_self,abs_zero] using
      (abs_nonneg _).trans (h 0)
  have hp' := leastMass_pos_of_perturb h hp
  have h₁ := Real.log_le_log hp' hu
  have h₂ := Real.log_le_log hp hv
  rw [Real.log_mul (Real.exp_pos δ).ne' hp.ne',Real.log_exp] at h₁
  rw [Real.log_mul (Real.exp_pos δ).ne' hp'.ne',Real.log_exp] at h₂
  unfold logKernel
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
