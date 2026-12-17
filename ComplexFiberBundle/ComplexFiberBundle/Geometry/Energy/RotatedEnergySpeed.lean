import ComplexFiberBundle.Geometry.Energy.RelativeEnergyCompetitor
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
open Complex LieAlgebra Filter MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

namespace Dirichlet
open BeltramiEnergy Set

namespace Reduction
open Evolution
open ComplexFiberBundle.Geometry.HodgeVariation.CompactReductionLog
variable {R : HiggsData J}

namespace Harmonic
open MetricJet

theorem real_kill (hp : HasPair R) {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target) (x y : L) :
    kill (R.dag i z x) (R.dag i z y) = conj (kill x y) := by
  have h := fiberMetric_symm R i z hz x (R.dag i z y)
  rw [fiberMetric, fiberMetric, dag_square, R.reduction.symmetric y x,hp,hp] at h
  exact h

omit [FiniteDimensional ℂ L] in
theorem polarize (q r a c : L) {b : ℂ} (hb : ‖b‖ < 1) :
    four b (fun v => 2 * dot (splitCoeff q r v) (splitCoeff a c v)) =
      -4 * (dot (splitCoeff a c 1) (splitCoeff q r (structureAt b I)) -
        dot (splitCoeff a c I) (splitCoeff q r (structureAt b 1))) := by
  obtain ⟨h1,h2,h3,h4⟩ := structure_entries b
  have hn := (det_pos hb).ne'
  rw [dot_split _ _ _ (structureAt b I),dot_split _ _ _ (structureAt b 1),h1,h2,h3,h4]
  simp only [four,tilt]
  rw [dot_cross _ _ _ _ (1+I),dot_cross _ _ _ _ (1-I),
    dot_comm (splitCoeff a c 1) (splitCoeff q r 1),
    dot_comm (splitCoeff a c 1) (splitCoeff q r I),
    dot_comm (splitCoeff a c I) (splitCoeff q r 1),
    dot_comm (splitCoeff a c I) (splitCoeff q r I)]
  simp only [add_re,add_im,sub_re,sub_im,I_re,I_im,one_re,one_im]
  field_simp
  unfold det
  ring

theorem speed_formula (hp : HasPair R) {i : ι} {z : ℂ}
    (hz : z ∈ (j.e i).target) {x y : L} (hx : R.dag i z x = x)
    (hy : R.dag i z y = y) (c : L) :
    -4 * (dot (realBar R i z c 1) y - dot (realBar R i z c I) x) =
    16 * (kill ((-I / 2:ℂ) • (x - I • y)) c).re := by
  have h₁ : kill (R.dag i z c) x = conj (kill c x) := by
    simpa only [hx] using real_kill hp hz c x
  have h₂ : kill (R.dag i z c) y = conj (kill c y) := by
    simpa only [hy] using real_kill hp hz c y
  simp only [realBar,splitCoeff,dot,kill,conj_I,map_one,one_smul,map_add,map_sub,
    map_smul,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at h₁ h₂ ⊢
  rw [h₁,h₂,LieModule.traceForm_comm ℂ L L x c,LieModule.traceForm_comm ℂ L L y c]
  norm_num [div_re,div_im,mul_re,mul_im]
  ring

theorem four_mono {b : ℂ} (hb : ‖b‖ ≤ 1/16) {p r v : ℂ → ℝ}
    (h : ∀ x, p x + v x ≤ r x) : four b p + four b v ≤ four b r := by
  have ha (x : ℂ) (u : ℝ) (hu : |u| ≤ ‖b‖) :
      (1+tilt b u) * (p x + v x) ≤ (1+tilt b u)*r x :=
    mul_le_mul_of_nonneg_left (h x) (by linarith [(tilt_bound hb hu).1])
  unfold four
  linarith [ha 1 (-b.re) (by rw [abs_neg]; exact abs_re_le_norm _),
    ha I b.re (abs_re_le_norm _),ha (1+I) (-b.im) (by rw [abs_neg]; exact abs_im_le_norm _),
    ha (1-I) b.im (abs_im_le_norm _)]

end Harmonic
end Reduction
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
