import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HarmonicQuotientIndependence
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HarmonicInvariantSubspace
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter NonlinearHodge.PaperGeometry
open scoped Manifold Topology ContDiff Matrix Matrix.Norms.Frobenius ComplexOrder
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.Algebra.RealFormDifferentialExtension

namespace ComplexFiberBundle.Geometry.HarmonicMetrics
open Siu Matrix
namespace JointGram

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u
local instance productTopology {r : ℕ} : TopologicalSpace (HMat r) := gramTopology
local instance productModule {r : ℕ} : Module ℝ (HMat r) := gramModule
local instance productCModule {r : ℕ} : Module ℂ (HMat r) := gramCModule
local instance productCharts {r : ℕ} : ChartedSpace (HMat r) (HMat r) := gramCharts

section Product
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {H R K T : E → HMat n} {z : E}

/-- The right logarithmic derivative of the Gram matrix of a commuting
pair is the sum of the two logarithmic derivatives. -/
theorem product_form (hH : DifferentiableAt ℝ H z) (hK : DifferentiableAt ℝ K z)
    (hR : R z * H z = 1) (hT : T z * K z = 1)
    (hc : ∀ x y, H x * T y = T y * H x) :
    reductionForm (H * K) (R * T) z =
      reductionForm H R z + reductionForm K T z := by
  ext1 v
  have e : (fun x => H x * T z) = (fun x => T z * H x) := funext fun x => hc x z
  have d := congrArg (fun f => fderiv ℝ f z v) e
  rw [fdMul hH (differentiableAt_const _),fdMul (differentiableAt_const _) hH,
    fderiv_const_apply,zero_apply,zero_mul,mul_zero,zero_add,add_zero] at d
  change R z * T z * fderiv ℝ (fun x => H x * K x) z v =
    R z * fderiv ℝ H z v + T z * fderiv ℝ K z v
  rw [fdMul hH hK,mul_add,add_comm]
  congr 1
  · rw [← mul_assoc, mul_assoc (R z),← d,← mul_assoc,mul_assoc,hT,mul_one]
  · rw [← mul_assoc,mul_assoc (R z),← hc,← mul_assoc,hR,one_mul]

end Product

section Equation
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X] {g : X → Bil E}
    {D : Type*} [TopologicalSpace D] {π : D → X}
    {H R K T : D → HMat n}

/-- The two sheetwise harmonic equations use the very same spatial metric. -/
theorem product_equation (hH : sheetwiseEquation π g H R) (hK : sheetwiseEquation π g K T)
    (hR : ∀ d, R d * H d = 1) (hT : ∀ d, T d * K d = 1)
    (hc : ∀ x y, H x * T y = T y * H x) :
    sheetwiseEquation π g (H * K) (R * T) := by
  intro p z hz τ hτ
  obtain ⟨dH,dR,eH⟩ := hH p z hz τ hτ
  obtain ⟨dK,dT,eK⟩ := hK p z hz τ hτ
  refine ⟨dH.mul dK,dR.mul dT,?_⟩
  intro e he
  have hb : reductionForm ((H * K) ∘ τ) ((R * T) ∘ τ) =ᶠ[𝓝 z]
      reductionForm (H ∘ τ) (R ∘ τ) + reductionForm (K ∘ τ) (T ∘ τ) := by
    filter_upwards [((dH.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono (fun _ h => h.differentiableAt (by simp)),
      ((dK.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono (fun _ h => h.differentiableAt (by simp))] with y hy hy'
    exact product_form (R := R ∘ τ) (T := T ∘ τ) hy hy' (hR _) (hT _)
      (fun _ _ => hc _ _)
  rw [hb.fderiv_eq,hb.self_of_nhds,
    fderiv_add (reductionForm_differentiableAt dH dR) (reductionForm_differentiableAt dK dT)]
  simp only [Pi.add_apply,add_apply,add_sub_add_comm,
    Finset.sum_add_distrib,eH e he,eK e he,add_zero]

end Equation

end JointGram
end ComplexFiberBundle.Geometry.HarmonicMetrics
end
