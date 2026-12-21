import NonlinearBKNMorphism.Analysis.Vanishing.ScalarFrame

/-!
# The real Hilbert–Schmidt energy of a scalar differential

The squared norm is taken on the complete real orthonormal frame.
Each complex basis vector contributes two real directions.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Scalar

open Bochner MetricTensor Coupling.Global MeasureTheory
open scoped Manifold ContDiff ComplexConjugate Topology

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local instance scalarEnergySmooth : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance scalarEnergyRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

/-- The complex-antilinear part of a real linear map. -/
def barPart (L : B →L[ℝ] ℂ) : B →L[ℝ] ℂ :=
  (2 : ℝ)⁻¹ • (L + Complex.I • L.comp
    ((Complex.I • ContinuousLinearMap.id ℂ B).restrictScalars ℝ))

omit [FiniteDimensional ℂ B] in
theorem barPart_apply (L : B →L[ℝ] ℂ) (v : B) :
    barPart L v = (L v + Complex.I * L (Complex.I • v)) / 2 := by
  change (2 : ℝ)⁻¹ • (L v + Complex.I * L (Complex.I • v)) = _
  rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,div_eq_mul_inv,mul_comm]

omit [FiniteDimensional ℂ B] in
theorem barPart_I (L : B →L[ℝ] ℂ) (v : B) :
    barPart L (Complex.I • v) = -Complex.I * barPart L v := by
  rw [barPart_apply,barPart_apply, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  linear_combination (L (Complex.I • v) / 2) * Complex.I_sq

omit [FiniteDimensional ℂ B] in
theorem barPart_plane (L : B →L[ℝ] ℂ) (v : B) :
    2 * (‖barPart L v‖ ^ 2 + ‖barPart L (Complex.I • v)‖ ^ 2) =
      (‖L v‖ ^ 2 + ‖L (Complex.I • v)‖ ^ 2) -
        2 * (conj (L v) * L (Complex.I • v)).im := by
  rw [barPart_I,norm_mul,norm_neg, Complex.norm_I, one_mul,barPart_apply,
    norm_div,show ‖(2 : ℂ)‖ = 2 from by norm_num, div_pow]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.conj_re,Complex.conj_im]
  ring

def square (L : S → B →L[ℝ] ℂ) (s : S) : ℝ :=
  ∑ i, (‖L s (unitaryFrame Ω hΩ s i)‖ ^ 2 +
    ‖L s (Complex.I • unitaryFrame Ω hΩ s i)‖ ^ 2)

theorem square_nonneg (L : S → B →L[ℝ] ℂ) (s : S) : 0 ≤ square Ω hΩ L s :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem barPart_square (L : S → B →L[ℝ] ℂ) (s : S) :
    2 * square Ω hΩ (fun y => barPart (L y)) s =
      square Ω hΩ L s - 2 * contraction (unitaryFrame Ω hΩ s)
        (fun v w => (conj (L s v) * L s w).im) := by
  unfold square contraction
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => barPart_plane _ _

local notation "TS" => TangentBundle 𝓘(ℝ,B) S

theorem continuous_square (L : S → B →L[ℝ] ℂ)
    (hl : ∀ s (p : S → B), ContinuousAt (fun y => (⟨y,p y⟩ : TS)) s →
      ContinuousAt (fun y => L y (p y)) s) : Continuous (square Ω hΩ L) := by
  have hu : ContinuousHermitian (unitaryFrame Ω hΩ) :=
    (baseMetric Ω hΩ).hermitian (unitaryFrame_spec Ω hΩ)
  let A := fun y => (innerₗ ℂ).compl₁₂ (L y).toLinearMap (L y).toLinearMap
  have h := hu.metric.contract A fun y p q hp hq => (hl y p hp).inner (𝕜 := ℝ) (hl y q hq)
  unfold square
  simpa only [A, LinearMap.compl₁₂_apply, innerₗ_apply_apply,
    real_inner_self_eq_norm_sq, Fintype.sum_sum_type, realFrame, Sum.elim_inl,Sum.elim_inr,
    Function.comp_apply, Finset.sum_add_distrib] using! h

variable (f : S → ℂ) (hf : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℂ) ∞ f)

include hf in
private theorem differential_continuous (s : S) (p : S → B)
    (hp : ContinuousAt (fun y => (⟨y,p y⟩ : TS)) s) :
    ContinuousAt (fun y => D B ℂ f y (p y)) s := by
  have ht := ((hf s).continuousAt_tangentMap (x₀ := ⟨s,p s⟩) (by simp)).comp
    (f := fun y => (⟨y,p y⟩ : TS)) hp
  simpa only [trivializationAt_model_space_apply] using!
    ((FiberBundle.continuousAt_totalSpace ℂ _).mp ht).2

include hf in
theorem continuous_df : Continuous (square Ω hΩ (D B ℂ f)) :=
  continuous_square Ω hΩ _ (differential_continuous f hf)

include hf in
theorem continuous_dbar :
    Continuous (square Ω hΩ (fun s => barPart (D B ℂ f s))) := by
  apply continuous_square
  intro s p hp
  simp only [barPart_apply]
  have hv := differential_continuous f hf s p hp
  have hp' := MetricTensor.continuousAt_smul s Complex.I p hp
  have hw := differential_continuous f hf s (fun y => Complex.I • p y) hp'
  exact (hv.add ((continuousAt_const (y := Complex.I)).mul hw)).div_const (2 : ℂ)

end NonlinearBKNMorphism.Vanishing.Scalar
