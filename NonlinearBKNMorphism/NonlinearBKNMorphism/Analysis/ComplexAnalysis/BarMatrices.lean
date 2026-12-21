import NonlinearBKNMorphism.Analysis.ComplexAnalysis.BarProduct
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Smooth matrix calculus with the entrywise norm

Multiplication is a bounded bilinear map. Inversion on the open
set of units is smooth by the adjugate formula.
-/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault

open Filter Set
open scoped Matrix.Norms.Elementwise ContDiff ComplexConjugate Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {x : E}

/-- Coefficients acting on a rank n frame. -/
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

theorem matrix_mul_smooth {U V : E → Square n}
    (hU : ContDiffAt ℝ ∞ U x) (hV : ContDiffAt ℝ ∞ V x) :
    ContDiffAt ℝ ∞ (fun y => U y * V y) x := by
  have hm : ContDiff ℂ ∞ (fun p : Square n × Square n => p.1 * p.2) :=
    (matrixProduct (m := Fin n) (n := Fin n) (l := Fin n)).isBoundedBilinearMap.contDiff
  exact (hm.restrict_scalars ℝ).contDiffAt.comp x (hU.prodMk hV)

private def detRows (n : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin n → ℂ) ℂ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := show Continuous (fun m : Fin n → Fin n → ℂ => (Matrix.of m).det) from
    (show Continuous (fun m : Fin n → Fin n → ℂ => Matrix.of m) from continuous_id).matrix_det

theorem matrix_det_smooth {U : E → Square n} (hU : ContDiffAt ℝ ∞ U x) :
    ContDiffAt ℝ ∞ (fun y => (U y).det) x := by
  have hd : ContDiff ℂ ∞ (detRows n) := (detRows n).contDiff
  exact (hd.restrict_scalars ℝ).contDiffAt.comp x hU

theorem matrix_inv_smooth {U : E → Square n} (hU : ContDiffAt ℝ ∞ U x)
    (hu : IsUnit (U x)) : ContDiffAt ℝ ∞ (fun y => (U y)⁻¹) x := by
  have hn := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have he : ContDiffAt ℝ ∞ (fun y i j => U y i j) x := hU
  change ContDiffAt ℝ ∞ (fun y i j => (U y)⁻¹ i j) x
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((matrix_det_smooth hU).inv hn.ne_zero).mul
  apply matrix_det_smooth
  apply contDiffAt_pi.mpr
  intro r
  apply contDiffAt_pi.mpr
  intro s
  by_cases hr : r = j
  · simp only [Matrix.updateRow_apply,hr,ite_true]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_apply,hr,ite_false]
    exact contDiffAt_pi.mp (contDiffAt_pi.mp he r) s

theorem matrix_unit_nhds {A : Square n} (h : IsUnit A) :
    {a : Square n | IsUnit a} ∈ 𝓝 A := by
  have hd : Continuous (fun a : Square n => a.det) := continuous_id.matrix_det
  have hn := ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  filter_upwards [hd.continuousAt.eventually_ne hn] with a ha
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ha)

omit [NormedSpace ℝ E] in
theorem matrix_eventually_unit {U : E → Square n} (hU : ContinuousAt U x)
    (hu : IsUnit (U x)) : ∀ᶠ y in 𝓝 x, IsUnit (U y) :=
  hU (matrix_unit_nhds hu)

end NonlinearBKNMorphism.Dolbeault
