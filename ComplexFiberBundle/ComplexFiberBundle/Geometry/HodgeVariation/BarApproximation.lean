import ComplexFiberBundle.Geometry.HodgeVariation.BarPointwise
import ComplexFiberBundle.Geometry.HodgeVariation.BarGlue

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

private theorem bar_pairing_bound {μ : Measure ℂ} {u v : ℂ → ℂ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ‖∫ z, u z * v z ∂μ‖ ≤ lpNorm u 2 μ * lpNorm v 2 μ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hu.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hv.aestronglyMeasurable]
  have h : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  have h' := integral_mul_norm_le_Lp_mul_Lq h
    (show MemLp u (ENNReal.ofReal 2) μ from by simpa using hu)
    (show MemLp v (ENNReal.ofReal 2) μ from by simpa using hv)
  simpa [one_div] using h'

private theorem bar_pairing_limit {μ : Measure ℂ} {u : ℕ → ℂ → ℂ} {v : ℂ → ℂ}
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ)
    (h : Tendsto (fun n => lpNorm (u n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, u n z * v z ∂μ) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => bar_pairing_bound (hu n) hv) ?_
  simpa only [zero_mul] using h.mul_const (lpNorm v 2 μ)

/-- Strong convergence of the approximants and local convergence of their
antiholomorphic derivatives to zero imply the weak Cauchy-Riemann equation. -/
theorem weakBar_of_approximants {U K : Set ℂ} (hK : IsCompact K)
    (f : ℕ → ℂ → ℂ) (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hs : ∀ n, tsupport (f n) ⊆ K)
    (g : ℂ → ℂ) (hg : MemLp g 2 volume)
    (hc : Tendsto (fun n => lpNorm (f n - g) 2 volume) atTop (𝓝 0))
    (hd : Tendsto (fun n => lpNorm (dbar (f n)) 2 (volume.restrict U)) atTop (𝓝 0)) :
    WeakBar U g 0 := by
  intro φ hφ hk ht
  have t : BarTest U φ := ⟨hφ,hk,ht⟩
  have tv : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hk
  have td : MemLp (dbar φ) 2 volume :=
    t.bar.smooth.continuous.memLp_of_hasCompactSupport t.bar.compact
  have ft (n : ℕ) : BarTest K (f n) :=
    ⟨hf n,IsCompact.of_isClosed_subset hK (isClosed_tsupport _) (hs n),hs n⟩
  have fv (n : ℕ) : MemLp (f n) 2 volume :=
    (hf n).continuous.memLp_of_hasCompactSupport (ft n).compact
  have fd (n : ℕ) : MemLp (dbar (f n)) 2 volume :=
    (ft n).bar.smooth.continuous.memLp_of_hasCompactSupport (ft n).bar.compact
  have h₁ := bar_pairing_limit (fun n => (fv n).sub hg) td hc
  have h₂ := bar_pairing_limit (fun n => (fd n).restrict U) (tv.restrict U) hd
  have hn : Tendsto (fun _ : ℕ => -(∫ z, g z * dbar φ z)) atTop (𝓝 (0 + (0 : ℂ))) := by
    refine (h₁.add h₂).congr' (Eventually.of_forall ?_)
    intro n
    have a : Integrable (fun z => f n z * dbar φ z) volume := (fv n).integrable_mul td
    have b : Integrable (fun z => g z * dbar φ z) volume := hg.integrable_mul td
    have c : Integrable (fun z => dbar (f n) z * φ z) volume := (fd n).integrable_mul tv
    have e : (∫ z in U, dbar (f n) z * φ z) = ∫ z, dbar (f n) z * φ z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (fun hz' => hz (ht hz')),mul_zero]
    have k := WeakBar.of_smooth (U := U) (hf n) φ hφ hk ht
    rw [integral_add a c] at k
    simp only [Pi.sub_apply,sub_mul]
    rw [e,integral_sub a b,sub_add_eq_add_sub,k,zero_sub]
  have h0 := tendsto_nhds_unique tendsto_const_nhds hn
  simpa using h0

/-- A weak solution represented locally by smooth functions has a holomorphic
representative, by the pointwise equation and Cauchy-Riemann. -/
theorem WeakBar.holomorphic_of_local {U : Set ℂ} {g : ℂ → ℂ} (hw : WeakBar U g 0)
    (hU : IsOpen U)
    (hlocal : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧ g =ᵐ[volume.restrict V] f) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ h =ᵐ[volume.restrict U] g := by
  obtain ⟨h,hs,he⟩ := glue_smooth_representative hlocal
  have hh : WeakBar U h 0 := hw.congr he.symm .rfl
  refine ⟨h,?_,he⟩
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  refine differentiableAt_complex_iff_differentiableAt_real.mpr
    ⟨(hs.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp),?_⟩
  have e := hh.dbar_eq hU hs (show ContDiffOn ℝ ∞ (0 : ℂ → ℂ) U from contDiffOn_const) hz
  simp only [dbar,smul_eq_mul,Pi.zero_apply] at e
  have e' := (mul_eq_zero.mp e).resolve_left (by norm_num)
  rw [smul_eq_mul,eq_neg_of_add_eq_zero_left e',mul_neg,← mul_assoc,
    Complex.I_mul_I,neg_one_mul,neg_neg]

end ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
end
