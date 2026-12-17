import ComplexFiberBundle.Geometry.HodgeVariation.GaugeClassReading
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalAdjointFrames
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeHolomorphicCoefficient
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothGaugeBox

import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic

noncomputable section
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {P E S G ι κ κ₀ η Z : Type*} [TopologicalSpace P] [TopologicalSpace S]
  [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {A : Atlas P E S G ι} {j : CurveAtlas S κ} {D : Charts S (Fin 2 → ℝ) κ₀}
  {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}
  {K : Subgroup G} {R : Set P}

/-- Two compact frames differ by right multiplication by a member of K. -/
theorem relative_compact (pr : Principal A D H) (hr : Isom.Reduction A K R)
    {p : P} {g k : G} (hg : A.R g p ∈ R) (hk : A.R k p ∈ R) : g⁻¹ * k ∈ K := by
  obtain ⟨s,hs⟩ := hr (A.π p)
  have hm := hs.self_of_nhds.2.2
  have hb (t : G) : A.π (A.R t p) = A.π p := ((A.fibers p _).mpr ⟨t,rfl⟩).symm
  obtain ⟨a,ha,ea⟩ := (hm _ (hb g)).mp hg
  obtain ⟨b,hb',eb⟩ := (hm _ (hb k)).mp hk
  have he : A.R ((a * (g⁻¹ * k)) * b⁻¹) (s (A.π p)) = s (A.π p) := by
    rw [← pr.act,← pr.act,ea,pr.act g (g⁻¹ * k),mul_inv_cancel_left,← eb,pr.act,mul_inv_cancel,pr.unit]
  have h := mul_inv_eq_one.mp (pr.free _ _ he)
  rw [show g⁻¹ * k = a⁻¹ * b from (inv_mul_eq_iff_eq_mul.mpr h.symm).symm]
  exact K.mul_mem (K.inv_mem ha) hb'

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

/-- Smooth adjoint frames and inverse frames in the original coordinates. -/
theorem smooth_adjoint_frames (hg : ComplexSemisimple H e) {c : ℂ → G} {z : ℂ}
    (hc : ProductChart.Into H c z) (v : Z) (l : Z →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun w => l (adjointAt H e (c w) v)) z ∧
    ContDiffAt ℝ ∞ (fun w => l (adjointAt H e (c w)⁻¹ v)) z := by
  obtain ⟨j,hj⟩ := H.cover (c z)
  let eval := fun T : Z →L[ℂ] Z => l (T v)
  have hEval : ContDiff ℝ ∞ eval := by
    exact (l.toContinuousLinearMap.contDiff.comp (ContinuousLinearMap.apply ℂ Z v).contDiff).restrict_scalars ℝ
  have aux (F : G → Z →L[ℂ] Z)
      (hF : ∀ y ∈ (H.c j).target, DifferentiableAt ℂ (fun w => F ((H.c j).symm w)) y) :
      ContDiffAt ℝ ∞ (fun w => l (F (c w) v)) z := by
    have hd : DifferentiableOn ℂ (fun w => F ((H.c j).symm w)) (H.c j).target :=
      fun y hy => (hF y hy).differentiableWithinAt
    have hsm := ((differentiableOn_analyticOnNhd (H.c j).open_target hd _
      ((H.c j).map_source hj)).contDiffAt (n := ∞)).restrict_scalars ℝ
    apply (hEval.contDiffAt.comp z (hsm.comp z (hc.2 j hj))).congr_of_eventuallyEq
    filter_upwards [hc.1.eventually ((H.c j).open_source.eventually_mem hj)] with w hw
    simp only [Function.comp_apply,eval,(H.c j).left_inv hw]
  exact ⟨aux (adjointAt H e) (hg.adjoint_hol j),
    aux (fun g => adjointAt H e g⁻¹) (hg.adjoint_inv_hol j)⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
/-- The transition between the selected compact frames is compact. -/
theorem transition_compact (U : FramedAtlas A j H u) (pr : Principal A D H)
    (hr : Isom.Reduction A K R) (c : κ → ℂ → G)
    (hc : ∀ i z, z ∈ (j.e i).target → A.R (c i z) (U.σ i z) ∈ R)
    (i k : κ) (x : S) (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    (c i (j.e i x))⁻¹ * (U.ratio pr i (U.sectionAt k x) * c k (j.e k x)) ∈ K := by
  apply relative_compact pr hr (hc i _ ((j.e i).map_source hi))
  have h := U.recover pr i (U.sectionAt k x) (by rw [U.projects k x hk]; exact hi)
  rw [U.projects k x hk] at h
  change A.R _ (U.sectionAt i x) ∈ R
  rw [← pr.act,h]
  exact hc k _ ((j.e k).map_source hk)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
