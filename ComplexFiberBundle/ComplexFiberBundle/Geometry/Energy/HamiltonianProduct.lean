import ComplexFiberBundle.Geometry.HodgeVariation.DiscPointReconstruction
import ComplexFiberBundle.Geometry.Energy.VerticalHarmonicSpace
import ComplexFiberBundle.Geometry.Energy.GaugeEnergyCharts
import ComplexFiberBundle.Geometry.Energy.MarkedSemiharmonicEnergy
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

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
variable {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace Y] {n : ℕ} {g : GroupFrame G L n} {Q : Principal g j Y}
  {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}
  [T2Space X] [CompactSpace X]

namespace ProductVariation


open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl

omit [FiniteDimensional ℂ L] in
theorem killing_speed (B : Module.Basis (Fin n) ℂ L) (a : ℝ → L) (ψ u : L)
    (ha : ∀ l : L →ₗ[ℂ] ℂ, HasDerivAt (fun t => l (a t)) (l (ψ + ⁅a 0,u⁆)) 0) :
    HasDerivAt (fun t => killingForm ℂ L (a t) (a t))
      (2 * killingForm ℂ L ψ (a 0)) 0 := by
  let b := ψ + ⁅a 0,u⁆
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun k t => B.coord k (a t) * killingForm ℂ L (B k) (a t))
    (A' := fun k => B.coord k b * killingForm ℂ L (B k) (a 0) +
      B.coord k (a 0) * killingForm ℂ L (B k) b)
    (fun k _ => (ha (B.coord k)).mul (ha (killingForm ℂ L (B k))))
  simp only [Finset.sum_add_distrib,← killingExpansion] at h
  rw [killingSwap (a 0) b,← two_mul] at h
  simpa only [b,map_add,LinearMap.add_apply,killing_bracket,add_zero] using h

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ConnectedSpace X]

/-- At a moving point we use any differentiable smooth frame. Only
the central identification and the Higgs slot of the infinitesimal
class are needed. The frame and the gauge term may vary by point. -/
def ReadsHiggs (P : HiggsData Q.adjoint) (T : W → VerticalHarmonic.V P)
    (q : W → quadratic j) : Prop :=
  ∀ i z, z ∈ (j.e i).target → ∃ a : W → L, a 0 = P.H.a i z ∧
    (∀ᶠ w in 𝓝 0, (q w).val i z = killingForm ℂ L (a w) (a w)) ∧
    ∀ w, ∃ u : L, ∀ l : L →ₗ[ℂ] ℂ, HasDerivAt (fun t : ℝ => l (a (t • w)))
      (l ((T w).val.2 i z + ⁅P.H.a i z, u⁆)) 0

theorem vertical_rate (Q : Principal g j Y) (P : HiggsData Q.adjoint)
    (T : W → VerticalHarmonic.V P) (q : W → quadratic j)
    (hcov : ReadsHiggs P T q) (ξ : RealTangent j) (w : W) :
    HasDerivAt (fun t : ℝ => quarterIntegral ξ (q (t • w)))
      (omegaB (centralPair Q P) (thetaClass (centralPair Q P) ξ)
        (VerticalHarmonic.toClass P (T w))) 0 := by
  classical
  let H := centralPair Q P
  let V : Vertical H := VerticalHarmonic.toClass P (T w)
  let d := QuadraticInvariant.mixed H V
  have hd (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
      HasDerivAt (fun t : ℝ => (q (t • w)).val i z) (2 * d.val i z) 0 := by
    obtain ⟨a,ha,he,hv⟩ := hcov i z hz
    obtain ⟨u,hu⟩ := hv w
    have hm : d.val i z = killingForm ℂ L ((T w).val.2 i z) (P.H.a i z) :=
      mixed_mk (H := H) (VerticalHarmonic.toCycle P (T w)) i z
    have hc : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
      have ht : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 ((0:ℝ) • w)) :=
        (continuous_id.smul continuous_const : Continuous (fun t : ℝ => t • w)).tendsto 0
      rwa [zero_smul] at ht
    have h₀ : a ((0:ℝ) • w) = P.H.a i z := by rw [zero_smul,ha]
    rw [hm,← h₀]
    refine (killing_speed g.B (fun t : ℝ => a (t • w)) _ u ?_).congr_of_eventuallyEq
      (hc.eventually he)
    simpa only [h₀] using hu
  obtain ⟨p⟩ := ‹ConnectedSpace X›.toNonempty
  obtain ⟨i,hi⟩ := j.cover p
  obtain ⟨r,hr,hD⟩ := Metric.isOpen_iff.mp (j.e i).open_target _ ((j.e i).map_source hi)
  obtain ⟨s,_,hh⟩ := sampling_formula j i _ r hr hD
  obtain ⟨a,ha⟩ := hh ξ
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun (z : s) (t : ℝ) => a z * (q (t • w)).val i z.val.val)
    (A' := fun z => a z * (2 * d.val i z.val.val))
    (fun z _ => (hd i _ (hD z.val.property)).const_mul (a z))
  change HasDerivAt (fun t : ℝ => (1/4 : ℂ) * functional ξ (q (t • w)))
    (omegaB H (thetaClass H ξ) V) 0
  rw [(hamiltonianHiggsVectorField.{0,_,_,_,_,_} ξ H).1,differential_eq]
  simp only [ha]
  apply ((h.const_mul (1/4 : ℂ))).congr_deriv
  change (1/4 : ℂ) * _ = (1/2 : ℂ) * ∑ z : s, a z * d.val i z.val.val
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

end ProductVariation
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
