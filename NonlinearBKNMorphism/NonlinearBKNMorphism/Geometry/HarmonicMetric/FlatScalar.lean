import NonlinearBKNMorphism.Geometry.HarmonicMetric.FlatDensity
import NonlinearBKNMorphism.Geometry.HarmonicMetric.FlatCurvature

/-!
# Scalar curvature of the product in the square elliptic charts

Using the symplectic density, the trace in the real coordinate frame
and the Hessian of the potential, the scalar curvature in the convention
of the first paper is 4/b. It is independent of the flat scale factor.
-/

noncomputable section
open Set Filter Topology Complex
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace NonlinearBKNMorphism.Polarized.Jumping.FlatFS

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 256

theorem invertible {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Z) :
    (metric a b x).IsInvertible := by
  let A := metric a b x
  have hi : Function.Injective A.toLinearMap := by
    intro v w he
    change A v = A w at he
    by_contra hn
    have hp : 0 < A (v-w) (I • (v-w)) := positive ha hb x _ (sub_ne_zero.mpr hn)
    rw [map_sub,he,sub_self] at hp
    exact (lt_irrefl (0:ℝ)) hp
  have hd : Module.finrank ℝ Z = Module.finrank ℝ (Z →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (Z →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).finrank_eq]
    simp
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) hd).mp hi
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem trace_real (A T : Bilinear 2) :
    traceA A T = (2:ℝ)⁻¹ * ∑ i : Idx 2,
      T (ContinuousLinearMap.inverse A (delta i)) (realFrame 2 i) := by
  have hd (x y : Z) : ∑ i, delta i x * T (realFrame 2 i) y = T x y := by
    have h : ∑ i, delta i x • realFrame 2 i = x := (realFrame 2).sum_repr x
    have ht := congrArg (fun v => T v y) h
    simpa only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul] using ht
  rw [traceA,Fintype.sum_prod_type]
  simp only [contractionCoeff,mul_assoc,← Finset.mul_sum,hd]

theorem inverse_eval (A : Bilinear 2) (hi : A.IsInvertible) (i : Idx 2) :
    A (ContinuousLinearMap.inverse A (delta i)) (realFrame 2 i) = 1 := by
  rcases hi with ⟨e,rfl⟩
  rw [ContinuousLinearMap.inverse_equiv]
  change e (e.symm (delta i)) (realFrame 2 i) = 1
  rw [e.apply_symm_apply]
  change (realFrame 2).repr (realFrame 2 i) i = 1
  simp

theorem curv_log_density {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x v w : Z) :
    curv (logDens (metric a b)) x v w = -4 / denom x ^ 2 * area 1 v w := by
  have h : logDens (metric a b) = potential (Real.log a + Real.log b) (-2) := by
    rw [logarithm ha hb]
    ext z
    simp [potential,sub_eq_add_neg]
  rw [h,curv_potential]
  ring

theorem curv_eval {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Z) (i : Idx 2) :
    curv (logDens (metric a b)) x (ContinuousLinearMap.inverse (metric a b x) (delta i))
      (realFrame 2 i) = if i.1 = 0 then 0 else -4/b := by
  have h := inverse_eval _ (invertible ha hb x) i
  rw [metric_apply] at h
  rw [curv_log_density ha hb]
  rcases i with ⟨i,j⟩
  fin_cases i
  · simp [area_apply,frame]
  · have hz (v : Z) : area 0 v (realFrame 2 (1,j)) = 0 := by simp [area_apply,frame]
    change a * area 0 _ (realFrame 2 (1,j)) + _ = 1 at h
    rw [hz,mul_zero,zero_add] at h
    have h₀ := (pos x).ne'
    have hb₀ := hb.ne'
    change -4 / denom x ^ 2 * _ = -4 / b
    field_simp at h ⊢
    linear_combination -h

theorem scalar_metric {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Z) :
    scalar (metric a b) x = 4 / b := by
  rw [scalar,trace_real]
  simp [curv_eval ha hb,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

end NonlinearBKNMorphism.Polarized.Jumping.FlatFS

