import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolumeCharts
import Mathlib

noncomputable section
open Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open Hadamard CompactRealFormMetricDescent

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def gramDet (G : Bil E) : ℝ := (metricGram G).det

private lemma gramDet_smooth : ContDiff ℝ ∞ (gramDet (E := E)) := by
  unfold gramDet
  simp_rw [Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  intro i _
  exact (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const


/-- The determinant defining the Lebesgue density is positive at every
positive definite form, so its square root is smooth there. -/
lemma chartVolumeDensity_smooth {G : Bil E} (hs : ∀ v w, G v w = G w v)
    (hp : ∀ v, v ≠ 0 → 0 < G v v) :
    ContDiffAt ℝ ∞ chartVolumeDensity G :=
  gramDet_smooth.contDiffAt.sqrt (metricGram_posDef hs hp).det_pos.ne'

open Polynomial in
private lemma detAtIdentity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • M).det) M.trace 0 := by
  let p := Matrix.det (1 + (X : ℝ[X]) • M.map C)
  have h (t : ℝ) : p.eval t = (1 + t • M).det := by
    unfold p
    rw [← coe_evalRingHom, RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    rcases eq_or_ne i j with hij | hij <;> simp [hij] <;> exact mul_comm _ _
  rw [← Matrix.derivative_det_one_add_X_smul]
  exact (p.hasDerivAt 0).congr_of_eventuallyEq (Eventually.of_forall fun t => (h t).symm)

private lemma lineVelocity {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G B : V) : HasDerivAt (fun t : ℝ => G + t • B) B 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id (0 : ℝ)).smul_const B).const_add G

/-- Variation in either argument of the metric contributes the same trace. -/
private lemma gramDet_slot (G B : Bil E) (D : E →L[ℝ] E)
    (hs : ∀ v w, G v w = G w v)
    (hB : (∀ v w, B v w = G v (D w)) ∨ (∀ v w, B v w = G w (D v))) :
    fderiv ℝ gramDet G B = gramDet G * LinearMap.trace ℝ E D.toLinearMap := by
  let b := Module.finBasis ℝ E
  let M := LinearMap.toMatrix b b D.toLinearMap
  have hprod (i j : Fin (Module.finrank ℝ E)) :
      (metricGram G * M) i j = G (b i) (D (b j)) := by
    have hh := congrArg (G (b i)) (b.sum_repr (D (b j)))
    simp only [map_sum, map_smul, smul_eq_mul] at hh
    rw [Matrix.mul_apply]
    refine Eq.trans (Finset.sum_congr rfl ?_) hh
    intro k _
    rw [show M k j = b.repr (D (b j)) k from LinearMap.toMatrix_apply b b D.toLinearMap k j,
      mul_comm]
    rfl
  have he (t : ℝ) : gramDet (G + t • B) = gramDet G * (1 + t • M).det := by
    unfold gramDet
    rw [← Matrix.det_mul, mul_add, mul_one, Matrix.mul_smul]
    rcases hB with h | h
    · apply congrArg Matrix.det
      ext i j
      rw [Matrix.add_apply, Matrix.smul_apply, hprod]
      change G (b i) (b j) + t * B (b i) (b j) = G (b i) (b j) + t * G (b i) (D (b j))
      rw [h]
    · rw [← Matrix.det_transpose (metricGram (G + t • B))]
      apply congrArg Matrix.det
      ext i j
      rw [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, hprod]
      change G (b j) (b i) + t * B (b j) (b i) = G (b i) (b j) + t * G (b i) (D (b j))
      rw [h, hs (b j) (b i)]
  have hd := lineVelocity G B
  have heq : G = G + (0 : ℝ) • B := by
    ext u w
    change G u w = G u w + (0 : ℝ) * B u w
    simp
  have h₁ := (gramDet_smooth.differentiable (by simp) G).hasFDerivAt
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  apply (h₁.comp_hasDerivAt_of_eq 0 hd heq).unique
  exact ((detAtIdentity M).const_mul (gramDet G)).congr_of_eventuallyEq
    (Eventually.of_forall he)

/-- The Gram density in the coordinate basis used for Riemannian
volume differentiates by the trace of the metric connection. -/
theorem volumeDensity_derivative {g : E → Bil E} {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {x : E} (hd : DifferentiableAt ℝ g x) (hs : ∀ v w, g x v w = g x w v)
    (hp : ∀ v, v ≠ 0 → 0 < g x v v) (hc : MetricCompatibleAt g Γ x) :
    DifferentiableAt ℝ (fun y => chartVolumeDensity (g y)) x ∧
    ∀ v : E, fderiv ℝ (fun y => chartVolumeDensity (g y)) x v =
      chartVolumeDensity (g x) * LinearMap.trace ℝ E (Γ x v).toLinearMap := by
  have hpos : 0 < gramDet (g x) := (metricGram_posDef hs hp).det_pos
  have hdet : DifferentiableAt ℝ gramDet (g x) := gramDet_smooth.differentiable (by simp) _
  have hcomp : DifferentiableAt ℝ (gramDet ∘ g) x := hdet.comp x hd
  refine ⟨hcomp.sqrt hpos.ne', ?_⟩
  intro v
  let D := Γ x v
  let B := (g x).comp D
  let C := ((g x).flip.comp D).flip
  have he : fderiv ℝ g x v = B + C := by
    ext u w
    exact hc v u w
  have hB := gramDet_slot (g x) B D hs (.inr (fun u w => hs (D u) w))
  have hC := gramDet_slot (g x) C D hs (.inl (fun _ _ => rfl))
  change fderiv ℝ (fun y => Real.sqrt ((gramDet ∘ g) y)) x v =
    Real.sqrt (gramDet (g x)) * LinearMap.trace ℝ E D.toLinearMap
  rw [fderiv_sqrt hcomp hpos.ne', smul_apply, smul_eq_mul,
    fderiv_comp x hdet hd, ContinuousLinearMap.comp_apply, he, map_add, hB, hC]
  have hn := (Real.sqrt_pos.mpr hpos).ne'
  simp only [Function.comp_apply]
  field_simp
  rw [Real.sq_sqrt hpos.le]
  ring

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
