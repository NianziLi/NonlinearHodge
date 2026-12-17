import ComplexFiberBundle.Geometry.Mabuchi.BesselLocalData

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E ι I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I]

/-- A cutoff supported in a prescribed neighborhood and identically one nearby. -/
theorem local_cutoff {U : Set E} {x₀ : E} (h : U ∈ 𝓝 x₀) :
    ∃ χ : E → ℝ, TestOn U χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∀ᶠ x in 𝓝 x₀, χ x = 1 := by
  obtain ⟨f,hf,hc,hs,_,he⟩ := exists_contDiff_tsupport_subset (n := ⊤) h
  let χ := fun x => Real.smoothTransition (2 * f x)
  have sub : tsupport χ ⊆ tsupport f := by
    apply closure_mono
    intro x hx
    by_contra ha
    have hz : f x = 0 := not_ne_iff.mp ha
    exact hx (by simp [χ,hz])
  refine ⟨χ,⟨⟨Real.smoothTransition.contDiff.comp (contDiff_const.mul hs),?_⟩,sub.trans hf⟩,
    fun x => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_⟩
  · exact IsCompact.of_isClosed_subset hc (isClosed_tsupport _) sub
  · have ht : (1:ℝ)/2 < f x₀ := by rw [he];norm_num
    filter_upwards [hs.continuous.continuousAt.eventually (lt_mem_nhds ht)] with x hx
    apply Real.smoothTransition.one_of_one_le
    change 1/2 < f x at hx
    linarith

/-- Extend finitely many coefficient germs vanishing at the center,
with the sum of the individual sup norm bounds strictly below one. -/
theorem small_extension {U : Set E} (hU : IsOpen U) {x₀ : E} (hx : x₀ ∈ U)
    {c : I → E → ℝ} (hc : ∀ i, ContDiffOn ℝ ∞ (c i) U) (hz : ∀ i, c i x₀ = 0) :
    ∃ (V : Set E) (d : I → E → ℝ) (δ : ℝ),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ 0 ≤ δ ∧ (Fintype.card I : ℝ) * δ < 1 ∧
      (∀ i, Test (d i)) ∧ (∀ i x, |d i x| ≤ δ) ∧ ∀ i, ∀ x ∈ V, d i x = c i x := by
  let δ : ℝ := 1 / ((Fintype.card I : ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have small : (Fintype.card I : ℝ) * δ < 1 := by
    unfold δ
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity : (0:ℝ) < Fintype.card I + 1)]
    linarith
  let Z := {x | x ∈ U ∧ ∀ i, |c i x| < δ}
  have hZ : Z ∈ 𝓝 x₀ := by
    refine inter_mem (hU.mem_nhds hx) (eventually_all.mpr fun i => ?_)
    have h0 : |c i x₀| < δ := by rw [hz,abs_zero]; exact hd
    exact ((hc i).contDiffAt (hU.mem_nhds hx)).continuousAt.abs.eventually (gt_mem_nhds h0)
  obtain ⟨χ,ht,hle,h1⟩ := local_cutoff hZ
  obtain ⟨V,hV,ho,hx'⟩ := _root_.eventually_nhds_iff.mp
    ((show ∀ᶠ x in 𝓝 x₀, x ∈ U from hU.mem_nhds hx).and h1)
  refine ⟨V,fun i => χ * c i,δ,ho,hx',fun _ h => (hV _ h).1,hd.le,small,?_,?_,?_⟩
  · intro i
    refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,ht.1.2.mul_right⟩
    by_cases h : x ∈ tsupport χ
    · exact ht.1.1.contDiffAt.mul ((hc i).contDiffAt (hU.mem_nhds (ht.2 h).1))
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_tsupport χ |>.isOpen_compl.mem_nhds h] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  · intro i x
    by_cases h : x ∈ tsupport χ
    · change |χ x * c i x| ≤ δ
      rw [abs_mul,abs_of_nonneg (hle x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hle x).2).trans ((ht.2 h).2 i).le
    · simpa [image_eq_zero_of_notMem_tsupport h] using hd.le
  · intro i x h
    change χ x * c i x = c i x
    rw [(hV x h).2,one_mul]

end ComplexFiberBundle.Analysis.Elliptic.Bessel
end
