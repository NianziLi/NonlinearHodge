import ComplexFiberBundle.Geometry.HodgeVariation.MovingFrameEquation
import ComplexFiberBundle.Geometry.HodgeVariation.HarmonicComponentFrame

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
open ComplexFiberBundle.Geometry.HodgeVariation.CompactReductionLog
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

open Dirichlet.Evolution
omit [FiniteDimensional ℂ L] in
private theorem projected_rotation {b : ℂ} (hb : ‖b‖ < 1) (q r : L) :
    (-I / 2 : ℂ) •
      (splitCoeff (q + conj b • r) (r + b • q) (structureAt b 1) -
       I • splitCoeff (q + conj b • r) (r + b • q) (structureAt b I)) =
      q - conj b • r := by
  have hv (w : ℂ) : splitCoeff (q + conj b • r) (r + b • q) (structureAt b w) =
      (I * coframe b w) • q + conj (I * coframe b w) • r := by
    rw [← intertwines hb w]
    simp only [coframe_apply,splitCoeff,map_add,map_mul,conj_conj]
    module
  rw [hv,hv]
  simp only [coframe_apply,map_one,conj_I,map_add,map_mul,map_neg]
  rw [show (-I / 2 : ℂ) = (-1 / 2 : ℂ) * I by ring]
  simp only [mul_smul,smul_add,smul_sub,smul_neg,add_smul,neg_smul,one_smul]
  simp only [smul_comm b I,smul_comm (conj b) I,smul_smul I I,I_mul_I,neg_smul,one_smul]
  module

omit [FiniteDimensional ℂ L] in
private theorem projected_field {b : ℂ} (hb : ‖b‖ < 1) (q r : L) :
    (det b : ℂ)⁻¹ • ((q + conj b • r) - conj b • (r + b • q)) = q := by
  have h : (det b : ℂ) ≠ 0 := ofReal_ne_zero.mpr (det_pos hb).ne'
  apply (smul_right_injective L h)
  simp only [smul_inv_smul₀ h]
  rw [show (det b : ℂ) = 1 - b * conj b by rw [det,ofReal_sub,ofReal_one,mul_conj]]
  module

variable [Nonempty X] (C : HitchinConnection P D) (K : Choices P)
    {i : ι} {z : ℂ} {E : ℂ → L ≃ₗ[ℂ] L} {τ : ℂ → L → L}
    {B B' q : ℂ → L} {m : BeltramiRep j}

/-- Both the rotated and the physical coefficient follow from the
same comparison of local unitary connections. -/
theorem projected_in_frame (h : admissible m 1) (hz : z ∈ (j.e i).target)
    (he : ∀ᶠ w in 𝓝 z, FrameEquation C K i (fun y => higgsFactor * m.v i y) E τ q B B' w) :
    let μ := higgsFactor * m.v i z
    let a := (component C K).val i z
    let R := alter P K
    a = E z (q z + conj μ • τ z (q z)) ∧
    (Harmonic.rotated R (component C K) m 1 h).val i z = E z (q z - conj μ • τ z (q z)) ∧
    higgsFactor⁻¹ • (det μ : ℂ)⁻¹ • (a - conj μ • R.dag i z a) =
      E z (higgsFactor⁻¹ • q z) := by
  intro μ a R
  have hs : ‖μ‖ < 1 := by
    have h₀ : ‖((1:ℝ):ℂ) * higgsFactor * m.v i z‖ < 1 :=
      lt_of_le_of_lt (h i z hz) (by norm_num)
    simpa only [ofReal_one,one_mul,μ] using h₀
  have H := he.self_of_nhds
  have hc : a = E z (q z + conj μ • τ z (q z)) :=
    component_in_frame C K hz H.lie (he.mono fun _ e => e.adj) H.bar H.dz H.metric
  refine ⟨hc,?_⟩
  have hm : R.dag i z (E z (q z)) = E z (τ z (q z)) := H.adj _
  have had : R.dag i z a = E z (τ z (q z)) + μ • E z (q z) := by
    rw [hc,map_add,map_smul,← hm,map_add,map_smulₛₗ,conj_conj,dag_square]
  rw [map_add,map_smul] at hc
  rw [rotated_val _ _ _ _ _ i z hz]
  simp only [realForm,ofReal_one,one_mul]
  change (-I / 2 : ℂ) • (splitCoeff a (R.dag i z a) (structureAt μ 1) -
    I • splitCoeff a (R.dag i z a) (structureAt μ I)) = _ ∧ _
  rw [had,hc,projected_rotation hs,projected_field hs,map_sub,map_smul,map_smul]
  exact ⟨rfl,rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
