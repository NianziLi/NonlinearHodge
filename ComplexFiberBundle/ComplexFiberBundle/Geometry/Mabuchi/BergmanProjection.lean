import ComplexFiberBundle.Geometry.Mabuchi.BergmanShiftFamily

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate
open ComplexFiberBundle.Analysis.Elliptic.Bessel
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (μ : Measure E) [μ.IsAddHaarMeasure]

def realComponent (u χ : E → ℂ) (x : E) := (u x * conj (χ x)).re

private theorem product_integrable {u χ : E → ℂ} {g : E → ℝ}
    (hu : MemLp (fun x => u x * conj (χ x)) 2 μ) (hg : Test g) :
    Integrable (fun x => u x * conj (χ x) * (g x : ℂ)) μ := by
  have hc : HasCompactSupport (fun x => (g x : ℂ)) :=
    IsCompact.of_isClosed_subset hg.2 (isClosed_tsupport _)
      (tsupport_comp_subset (g := fun z : ℝ => (z : ℂ)) (by simp) _)
  have hm : MemLp (fun x => (g x : ℂ)) 2 μ :=
    (Complex.continuous_ofReal.comp hg.1.continuous).memLp_of_hasCompactSupport hc
  exact hu.integrable_mul hm

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem real_integral {u χ : E → ℂ} {g : E → ℝ}
    (hi : Integrable (fun x => u x * conj (χ x) * (g x : ℂ)) μ) :
    (∫ x, realComponent u χ x * g x ∂μ) =
      (∫ x, u x * conj (χ x) * (g x : ℂ) ∂μ).re := by
  have he : (∫ x, (u x * conj (χ x) * (g x : ℂ)).re ∂μ) =
      (∫ x, u x * conj (χ x) * (g x : ℂ) ∂μ).re := integral_re hi
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,realComponent]
    using he

/-- Pair a complex test identity with the weak solution before taking real
parts. The complex integral of the operator vanishes by hypothesis. -/
theorem project_expansion {u χ v : E → ℂ} {a : ι → E → ℂ} {g : E → ℝ} {G : ι → E → ℝ}
    (hχ : MemLp (fun x => u x * conj (χ x)) 2 μ)
    (ha : ∀ i, MemLp (fun x => u x * conj (a i x)) 2 μ)
    (hg : Test g) (hG : ∀ i, Test (G i))
    (hw : (∫ x, u x * conj (v x) ∂μ) = 0)
    (he : ∀ x, χ x * (g x : ℂ) - 4 * v x = ∑ i, a i x * (G i x : ℂ)) :
    (∫ x, realComponent u χ x * g x ∂μ) =
      ∑ i, ∫ x, realComponent u (a i) x * G i x ∂μ := by
  let A := fun x => u x * conj (χ x) * (g x : ℂ)
  let B := fun i x => u x * conj (a i x) * (G i x : ℂ)
  have hA : Integrable A μ := product_integrable μ hχ hg
  have hB (i) (_ : i ∈ Finset.univ) : Integrable (B i) μ := product_integrable μ (ha i) (hG i)
  have eq : (fun x => 4 * (u x * conj (v x))) = fun x => A x - ∑ i, B i x := by
    funext x
    have h := congrArg (fun z => u x * conj z) (he x)
    simp only [map_sub,map_mul,map_sum,Complex.conj_ofReal,map_ofNat,mul_sub,
      Finset.mul_sum,← mul_assoc] at h
    unfold A B
    apply eq_sub_iff_add_eq.mpr
    rw [← h]
    ring
  have hz : (∫ x, 4 * (u x * conj (v x)) ∂μ) = 0 := by rw [integral_const_mul,hw,mul_zero]
  rw [eq,integral_sub hA (integrable_finsetSum _ hB),integral_finsetSum _ hB] at hz
  rw [real_integral μ hA,sub_eq_zero.mp hz,Complex.re_sum]
  exact Finset.sum_congr rfl fun i hi => (real_integral μ (hB i hi)).symm

variable [FiniteDimensional ℝ E]

/-- Complex cutoffs account for both real components of the equation.
The induction ranges over all cutoffs, so all first-order couplings on the
right are covered by the same estimate at the previous order. -/
theorem regular_from_expansion (b : Module.Basis ι ℝ E)
    (u : E → ℂ) (L : (E → ℂ) → E → ℂ)
    (hl : ∀ χ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      MemLp (fun x => u x * conj (χ x)) 2 μ)
    (hw : ∀ g : E → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, u x * conj (L g x) ∂μ) = 0)
    (hex : ∀ χ : E → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∃ (A : E → ℂ) (B : ι → E → ℂ),
        ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
        (∀ i, ContDiff ℝ ∞ (B i) ∧ HasCompactSupport (B i)) ∧
        ∀ g, Test g → ∀ x,
          χ x * (shift b g x : ℂ) - 4 * L (fun z => χ z * (g z : ℂ)) x =
            A x * (g x : ℂ) + ∑ i, B i x * (jet b [i] g x : ℂ)) :
    ∀ χ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ realComponent u χ =ᵐ[μ] g := by
  let S := {χ : E → ℂ // ContDiff ℝ ∞ χ ∧ HasCompactSupport χ}
  let w : S → E → ℝ := fun i => realComponent u i.1
  let N : S → S := fun i => ⟨-i.1,i.2.1.neg,i.2.2.neg⟩
  have hn (i) : w (N i) = -w i := by
    funext x
    simp [w,N,realComponent]
  have hm (i : S) : MemLp (w i) 2 μ := by
    have h := hl i.1 i.2.1 i.2.2
    exact h.of_le (Complex.reCLM.continuous.comp_aestronglyMeasurable h.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        change ‖(u x * conj (i.1 x)).re‖ ≤ _
        rw [Real.norm_eq_abs]
        exact Complex.abs_re_le_norm _)
  have hc (i : S) : HasCompactSupport (w i) := by
    apply i.2.2.mono'
    intro x hx
    by_contra hz
    exact hx (by simp [w,realComponent,image_eq_zero_of_notMem_tsupport hz])
  intro χ hχ hk
  refine smooth_of_shift_family b μ w N hn hm hc ?_ ⟨χ,hχ,hk⟩
  intro i
  obtain ⟨A,B,hA,hAc,hB,he⟩ := hex i.1 i.2.1 i.2.2
  let a : Option ι → S
    | none => ⟨A,hA,hAc⟩
    | some j => ⟨B j,hB j⟩
  refine ⟨a,?_⟩
  intro g hg
  have hg' : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg.1
  have h0 := hw (fun x => i.1 x * (g x : ℂ)) (i.2.1.mul hg')
    (i.2.2.mul_right (f' := fun x => (g x : ℂ)))
  refine project_expansion μ (a := fun j => (a j).1)
    (hl i.1 i.2.1 i.2.2) (fun j => hl _ (a j).2.1 (a j).2.2)
    (hg.shift b) (fun j => hg.jet b (firstWord j)) h0 ?_
  intro x
  rw [Fintype.sum_option]
  exact he g hg x

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
