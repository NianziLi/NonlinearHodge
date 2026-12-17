import ComplexFiberBundle.Geometry.HodgeVariation.FrameRepresentationDerivative

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle
open NzLean.NonlinearHarmonicMetrics.Lemma54
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Geometry.HarmonicMetrics
open NonlinearHodge.PaperGeometry.LocalDolbeault
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Frobenius

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal

universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ}
local instance frameAdjointTopology : TopologicalSpace (HMat n) :=
  (inferInstance : NormedAddCommGroup (HMat n)).toUniformSpace.toTopologicalSpace
local instance frameAdjointModule : Module ℝ (HMat n) :=
  (inferInstance : NormedSpace ℝ (HMat n)).toModule
local instance frameAdjointCModule : Module ℂ (HMat n) :=
  (inferInstance : NormedSpace ℂ (HMat n)).toModule
local instance frameAdjointCharts : ChartedSpace (HMat n) (HMat n) := chartedSpaceSelf _


variable (G : ComplexManifold.{u}) [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [IsTopologicalGroup G.carrier] [ConnectedSpace G.carrier]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] [FiniteDimensional ℂ G.model]

/-- The mixed component of the principal Higgs equation makes the
Higgs coefficient holomorphic in a solution of the frame equation. -/
theorem adjoint_frame_holomorphic (hG : IsComplexReductive G.model G.carrier)
    {g : ℂ → G.carrier} {T : ℂ → G.model} {B : G.model} {z : ℂ}
    (hc : ContinuousAt g z)
    (hd : DifferentiableAt ℝ (fun w =>
      chartAt G.model (1 : G.carrier) (g w * (g z)⁻¹)) z)
    (he : dbar (fun w => chartAt G.model (1 : G.carrier) (g w * (g z)⁻¹)) z 1 = -B)
    (hT : DifferentiableAt ℝ T z)
    (hBT : dbar T z 1 + algebraBracket (unitProduct G) B (T z) = 0) :
    DifferentiableAt ℂ (fun w => localAd G (g w)⁻¹ (T w)) z := by
  obtain ⟨n,ρ,σ,hρ,_,hσ,hinj⟩ := unitaryDifferential G hG ⊥
    (by simpa only [Subgroup.coe_bot] using (isCompact_singleton (x := (1 : G.carrier))))
  let r := fun w => g w * (g z)⁻¹
  have hr : r z = 1 := mul_inv_cancel _
  let W := fun w => ρ (r w)
  let V := fun w => ρ (r w)⁻¹
  obtain ⟨hW,hV,hR⟩ := frame_representation_derivative G ρ σ hρ hσ hr
    (hc.mul continuousAt_const) hd
  have hb : dbar W z 1 = -σ B := by
    refine hR.trans ?_
    change σ (dbar (fun w => chartAt G.model (1 : G.carrier) (g w * (g z)⁻¹)) z 1) = _
    rw [he,map_neg]
  have ht : dbar (σ ∘ T) z 1 + (σ B * σ (T z) - σ (T z) * σ B) = 0 := by
    rw [dbar_holomorphic_comp σ.differentiableAt hT,σ.hasFDerivAt.fderiv,
      ← representation_bracket G ρ σ hρ hσ,← map_add,hBT,map_zero]
  have hh : DifferentiableAt ℂ (fun w => V w * σ (T w) * W w) z :=
    matrix_frame_holomorphic (T := σ ∘ T)
      (σ.differentiableAt.restrictScalars ℝ |>.comp z hT) hV hW
      (by unfold V; rw [hr,inv_one,map_one]) (by unfold W; rw [hr,map_one])
      (by intro w; unfold V W; rw [← map_mul,inv_mul_cancel,map_one]) hb ht
  obtain ⟨P,hP⟩ := σ.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let U : HMat n →L[ℂ] G.model := P.toContinuousLinearMap
  have hleft (v : G.model) : U (σ v) = v := LinearMap.congr_fun hP v
  apply (U.differentiableAt.comp z ((hh.const_mul (ρ (g z)⁻¹)).mul_const (ρ (g z)))).congr_of_eventuallyEq
  filter_upwards with w
  have e : ρ (g w)⁻¹ = ρ (g z)⁻¹ * V w := by
    unfold V
    rw [← map_mul]
    simp only [r,mul_inv_rev,inv_inv,inv_mul_cancel_left]
  have e' : W w * ρ (g z) = ρ (g w) := by
    unfold W
    rw [← map_mul]
    simp [r,mul_assoc]
  symm
  change U (ρ (g z)⁻¹ * (V w * σ (T w) * W w) * ρ (g z)) = _
  rw [mul_assoc, mul_assoc (V w * _), e', ← mul_assoc, ← mul_assoc, ← e]
  simpa only [representation_localAd G ρ σ hσ,inv_inv] using hleft (localAd G (g w)⁻¹ (T w))


omit [FiniteDimensional ℂ G.model] in
theorem localAd_mul (hG : IsComplexReductive G.model G.carrier) (a b : G.carrier)
    (v : G.model) : localAd G (a * b) v = localAd G a (localAd G b v) := by
  obtain ⟨n,ρ,σ,_,_,hσ,hinj⟩ := unitaryDifferential G hG ⊥
    (by rw [Subgroup.coe_bot]; exact isCompact_singleton)
  apply hinj
  simp only [representation_localAd G ρ σ hσ, mul_inv_rev, map_mul, mul_assoc]

end ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal
end
