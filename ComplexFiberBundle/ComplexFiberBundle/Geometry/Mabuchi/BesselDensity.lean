import ComplexFiberBundle.Geometry.Mabuchi.BesselData

noncomputable section
open Function Filter Set MeasureTheory
open scoped Topology ContDiff SchwartzMap Laplacian LineDeriv
open FourierTransform Real
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace SchwartzShift
open SchwartzMap

section Euclidean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def symbol (x : E) : ℝ := 1 + (2 * π)^2 * ‖x‖^2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem temperate : (symbol (E := E)).HasTemperateGrowth := by
  unfold symbol
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inverse_temperate : (fun x : E => (symbol x)⁻¹).HasTemperateGrowth := by
  have h : (fun x : E => (2 * π) • x).HasTemperateGrowth := by fun_prop
  have hh := (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (-1)).comp h
  simpa only [Function.comp_def,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    Real.rpow_neg_one,symbol] using hh

theorem multiplier (f : 𝓢(E,ℂ)) :
    f - Δ f = fourierMultiplierCLM ℂ symbol f := by
  have h1 : (fun _ : E => (1 : ℝ)).HasTemperateGrowth := by fun_prop
  have h2 : (fun x : E => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  have h3 : ((2 * π)^2 • (fun x : E => ‖x‖ ^ 2)).HasTemperateGrowth := by
    change (fun x : E => (2 * π)^2 * ‖x‖^2).HasTemperateGrowth
    fun_prop
  have he : symbol (E := E) =
      (fun _ : E => (1 : ℝ)) + (2 * π)^2 • (fun x : E => ‖x‖ ^ 2) := rfl
  rw [laplacian_eq_fourierMultiplierCLM,neg_smul,sub_neg_eq_add,he,
    fourierMultiplierCLM_apply,fourierMultiplierCLM_apply,smulLeftCLM_add h1 h3,
    _root_.add_apply,smulLeftCLM_smul h2,_root_.smul_apply,
    fourierInv_add,fourierInv_smul]
  simp

theorem complex_surjective : Surjective (fun f : 𝓢(E,ℂ) => f - Δ f) := by
  intro f
  refine ⟨fourierMultiplierCLM ℂ (fun x : E => (symbol x)⁻¹) f,?_⟩
  have he : (symbol (E := E)) * (fun x : E => (symbol x)⁻¹) = fun _ => (1 : ℝ) := by
    ext x
    exact mul_inv_cancel₀ (show symbol x ≠ 0 by unfold symbol; positivity)
  dsimp only
  rw [multiplier,fourierMultiplierCLM_fourierMultiplierCLM_apply temperate inverse_temperate,
    he,fourierMultiplierCLM_const]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
theorem post_laplacian (f : 𝓢(E,ℂ)) :
    Δ (postcompCLM Complex.reCLM f) = postcompCLM Complex.reCLM (Δ f) := by
  ext x
  rw [laplacian_apply,postcompCLM_apply,laplacian_apply]
  exact (f.smooth 2).contDiffAt.laplacian_CLM_comp_left (l := Complex.reCLM)

theorem real_surjective : Surjective (fun f : 𝓢(E,ℝ) => f - Δ f) := by
  intro f
  obtain ⟨g,hg⟩ := complex_surjective (postcompCLM Complex.ofRealCLM f)
  refine ⟨postcompCLM Complex.reCLM g,?_⟩
  dsimp only at hg ⊢
  rw [post_laplacian,← map_sub,hg]
  ext x
  simp

end Euclidean

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (b : Module.Basis ι ℝ E)

def forward (b : Module.Basis ι ℝ E) : 𝓢(E,ℝ) →L[ℝ] 𝓢(E,ℝ) :=
  ContinuousLinearMap.id ℝ _ - ∑ i,
    (LineDeriv.lineDerivOpCLM ℝ 𝓢(E,ℝ) (b i)).comp (LineDeriv.lineDerivOpCLM ℝ 𝓢(E,ℝ) (b i))

theorem explicit (f : 𝓢(E,ℝ)) :
    forward b f = f - ∑ i, ∂_{b i} (∂_{b i} f) := by
  rw [forward,_root_.sub_apply,_root_.sum_apply]
  rfl

theorem coe_forward (f : 𝓢(E,ℝ)) : ⇑(forward b f) = shift b f := by
  funext x
  rw [explicit,_root_.sub_apply,_root_.sum_apply]
  rfl

theorem coe_twice (f : 𝓢(E,ℝ)) : ⇑(forward b (forward b f)) = op b f := by
  rw [coe_forward,coe_forward]
  rfl

variable [FiniteDimensional ℝ E]

theorem surjective : Surjective (forward b) := by
  let Z := EuclideanSpace ℝ ι
  let a := EuclideanSpace.basisFun ι ℝ
  let e : E ≃L[ℝ] Z := (b.equiv a.toBasis (Equiv.refl ι)).toContinuousLinearEquiv
  have he (i : ι) : e (b i) = a i := b.equiv_apply i a.toBasis (Equiv.refl ι)
  let T : 𝓢(Z,ℝ) →L[ℝ] 𝓢(E,ℝ) := compCLMOfContinuousLinearEquiv ℝ e
  intro f
  obtain ⟨g,hg⟩ := real_surjective (compCLMOfContinuousLinearEquiv ℝ e.symm f)
  refine ⟨T g,?_⟩
  have hs : forward b (T g) = T (g - Δ g) := by
    rw [explicit,map_sub,laplacian_eq_sum a,map_sum]
    apply congrArg (fun z => T g - z)
    apply Finset.sum_congr rfl
    intro i _
    unfold T
    rw [lineDerivOp_compCLMOfContinuousLinearEquiv,
      lineDerivOp_compCLMOfContinuousLinearEquiv,he]
  dsimp only at hg
  rw [hs,hg]
  ext x
  change f (e.symm (e x)) = f x
  rw [e.symm_apply_apply]

theorem surjective_twice : Surjective (fun f : 𝓢(E,ℝ) => forward b (forward b f)) :=
  (surjective b).comp (surjective b)

end SchwartzShift

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (b : Module.Basis ι ℝ E)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

open SchwartzShift

/-- The range of the squared shifted Laplacian on smooth compactly
supported tests is dense for any real basis and any additive Haar measure. -/
theorem dense_op : Dense {v : Lp ℝ 2 μ |
    ∃ f : E → ℝ, Test f ∧ (v : E → ℝ) =ᵐ[μ] op b f} := by
  let T : 𝓢(E,ℝ) →L[ℝ] 𝓢(E,ℝ) := (forward b).comp (forward b)
  let L := SchwartzMap.toLpCLM ℝ ℝ 2 μ
  have hT : DenseRange T := (surjective_twice b).denseRange
  have hL : DenseRange L := SchwartzMap.denseRange_toLpCLM (by norm_num)
  have hd := (hL.comp hT L.continuous).dense_image (L.continuous.comp T.continuous)
    SchwartzMap.dense_hasCompactSupport
  apply hd.mono
  rintro _ ⟨f,hf,rfl⟩
  refine ⟨f,⟨f.smooth ⊤,hf⟩,?_⟩
  rw [← coe_twice]
  exact (T f).coeFn_toLp 2 μ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem pairing {u : E → ℝ} (hu : MemLp u 2 μ) {v : Lp ℝ 2 μ} {f : E → ℝ}
    (hv : (v : E → ℝ) =ᵐ[μ] f) :
    inner ℝ (hu.toLp u) v = ∫ x, u x * f x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp,hv] with x hux hvx
  rw [hux,hvx,Real.inner_apply,mul_comm]

theorem norm_test_bound (u : E → ℝ) (hu : MemLp u 2 μ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ f : E → ℝ, Test f → |∫ x, u x * op b f x ∂μ| ≤ C * lpNorm (op b f) 2 μ) :
    lpNorm u 2 μ ≤ C := by
  let U := hu.toLp u
  have hclosed : IsClosed {v : Lp ℝ 2 μ | |inner ℝ U v| ≤ C * ‖v‖} :=
    isClosed_le (continuous_const.inner continuous_id).abs (continuous_const.mul continuous_norm)
  have hb : |inner ℝ U U| ≤ C * ‖U‖ := by
    apply closure_minimal _ hclosed (dense_op b μ U)
    rintro v ⟨f,hf,hv⟩
    change |inner ℝ (hu.toLp u) v| ≤ C * ‖v‖
    rw [pairing μ hu hv,Lp.norm_def,eLpNorm_congr_ae hv,toReal_eLpNorm]
    exact h f hf
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),pow_two] at hb
  have hn : ‖U‖ = lpNorm u 2 μ := (Lp.norm_toLp u hu).trans toReal_eLpNorm
  rw [← hn]
  rcases (norm_nonneg U).eq_or_lt with he|hp
  · rwa [← he]
  · exact le_of_mul_le_mul_right hb hp

end ComplexFiberBundle.Analysis.Elliptic.Bessel
end
