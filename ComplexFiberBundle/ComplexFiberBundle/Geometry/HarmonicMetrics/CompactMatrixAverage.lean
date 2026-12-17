import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Unitarizing a continuous matrix representation on a compact subgroup -/

noncomputable section
open Matrix MeasureTheory Set
open scoped Matrix ComplexOrder
namespace ComplexFiberBundle.Geometry.HarmonicMetrics

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

open scoped MatrixOrder in
private theorem positiveSquare {Q : Mat} (hQ : Q.PosDef) :
    ∃ B : Matˣ, Q = B.valᴴ * B.val := by
  obtain ⟨hB,h⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_isStrictlyPositive_sqrt_and_eq_sqrt_mul_sqrt.mp
      hQ.isStrictlyPositive
  refine ⟨hB.isUnit.unit, ?_⟩
  change Q = star (CFC.sqrt Q) * CFC.sqrt Q
  rw [hB.isSelfAdjoint.star_eq]
  exact h

private theorem compactIntegrable {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [NormedAddCommGroup Y] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {f : X → Y} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

open scoped Matrix.Norms.Frobenius

local instance averageTopology : TopologicalSpace Mat :=
  (inferInstance : NormedAddCommGroup Mat).toUniformSpace.toTopologicalSpace

/-- Conjugate transposition viewed as a real-linear operator. -/
private def adjointReal (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun P => Pᴴ
      map_add' := fun P Q => conjTranspose_add P Q
      map_smul' := by
        intro r P
        rw [conjTranspose_smul, star_trivial, RingHom.id_apply] }

/-- Real part of the quadratic evaluation at a fixed vector. -/
private def evaluateReal (x : Fin n → ℂ) : Mat →L[ℝ] ℝ :=
  let q : Mat →ₗ[ℝ] ℂ :=
    { toFun := fun P => star x ⬝ᵥ (P *ᵥ x)
      map_add' := by
        intro P Q
        rw [add_mulVec, dotProduct_add]
      map_smul' := by
        intro r P
        rw [smul_mulVec, dotProduct_smul, RingHom.id_apply] }
  Complex.reCLM.comp q.toContinuousLinearMap

/-- A continuous Gram family with value one at the identity has a
positive definite integral against any measure positive on open sets. -/
private theorem gramIntegral_pos {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [One X] (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    (W : X → Mat) (hw : Continuous W) (hn : ∀ k, (W k).PosSemidef) (ho : W 1 = 1) :
    (∫ k, W k ∂μ).PosDef := by
  have hi : Integrable W μ := compactIntegrable hw
  have hh : (∫ k, W k ∂μ).IsHermitian := by
    change adjointReal n (∫ k, W k ∂μ) = _
    rw [← (adjointReal n).integral_comp_comm hi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun k => (hn k).isHermitian.eq)
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hh
  intro x hx
  apply RCLike.pos_iff.mpr
  refine ⟨?_,hh.im_star_dotProduct_mulVec_self x⟩
  change 0 < evaluateReal x (∫ k, W k ∂μ)
  rw [← (evaluateReal x).integral_comp_comm hi]
  have hc : Continuous (fun k => evaluateReal x (W k)) := (evaluateReal x).continuous.comp hw
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (1 : X)) hc
    (hc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)
    (fun k => (hn k).re_dotProduct_nonneg x) ?_
  rw [ho]
  exact (Matrix.PosDef.re_dotProduct_pos (A := (1 : Mat)) Matrix.PosDef.one hx).ne'

variable {G : Type*} [Group G]

private theorem conjugate_of_preserved (A : G →* Mat) (B : Matˣ) (g : G)
    (h : (A g)ᴴ * (B.valᴴ * B.val) * A g = B.valᴴ * B.val) :
    (B.val * A g * (↑(B⁻¹) : Mat))ᴴ = B.val * A (g⁻¹) * (↑(B⁻¹) : Mat) := by
  let D : Mat := ↑(B⁻¹)
  have hd : B.val * D = 1 := B.val_inv
  have he : D * B.val = 1 := B.inv_val
  have hl : (B.val * A g * D)ᴴ * (B.val * A g * D) = 1 := by
    calc
      _ = Dᴴ * ((A g)ᴴ * (B.valᴴ * B.val) * A g) * D := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Dᴴ * (B.valᴴ * B.val) * D := by rw [h]
      _ = (B.val * D)ᴴ * (B.val * D) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hd,conjTranspose_one,one_mul]
  have hr : (B.val * A g * D) * (B.val * A (g⁻¹) * D) = 1 := by
    calc
      _ = B.val * (A g * (D * B.val) * A (g⁻¹)) * D := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [he,mul_one,← map_mul,mul_inv_cancel,map_one,mul_one,hd]
  exact left_inv_eq_right_inv hl hr

/-- Haar averaging on the compact subgroup followed by a positive
square root makes the restriction unitary. The inverse in the averaged
integrand ensures that only left invariance is needed. -/
theorem compactMatrixAverage [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (K : Subgroup G) (hK : IsCompact (K : Set G)) (A : G →* Matrix (Fin n) (Fin n) ℂ)
    (hA : Continuous A) :
    ∃ B : (Matrix (Fin n) (Fin n) ℂ)ˣ, ∀ g ∈ K,
      (B.val * A g * (↑(B⁻¹) : Mat))ᴴ = B.val * A (g⁻¹) * (↑(B⁻¹) : Mat) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : MeasurableSpace K := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haar
  let W : K → Mat := fun k => (A ((k : G)⁻¹))ᴴ * A ((k : G)⁻¹)
  have hC : Continuous (fun k : K => A ((k : G)⁻¹)) :=
    hA.comp (continuous_subtype_val.inv)
  have hw : Continuous W := ((adjointReal n).continuous.comp hC).mul hC
  have hi : Integrable W μ := compactIntegrable hw
  have hq := gramIntegral_pos μ W hw (fun _ => posSemidef_conjTranspose_mul_self _)
    (by simp [W])
  obtain ⟨B,hB⟩ := positiveSquare hq
  refine ⟨B,?_⟩
  intro g hg
  apply conjugate_of_preserved A B g
  rw [← hB]
  let a : K := ⟨g,hg⟩
  have ht (k : K) : W (a⁻¹ * k) = (A g)ᴴ * W k * A g := by
    change (A ((g⁻¹ * (k : G))⁻¹))ᴴ * A ((g⁻¹ * (k : G))⁻¹) =
      (A g)ᴴ * ((A ((k : G)⁻¹))ᴴ * A ((k : G)⁻¹)) * A g
    rw [_root_.mul_inv_rev,inv_inv,map_mul,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hI : Integrable (fun k => (A g)ᴴ * W k) μ :=
    compactIntegrable (continuous_const.mul hw)
  calc
    _ = (∫ k, (A g)ᴴ * W k ∂μ) * A g := by rw [integral_const_mul_of_integrable hi]
    _ = ∫ k, (A g)ᴴ * W k * A g ∂μ := (integral_mul_const_of_integrable hI).symm
    _ = ∫ k, W (a⁻¹ * k) ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun k => (ht k).symm)
    _ = _ := integral_mul_left_eq_self W (a⁻¹)

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
