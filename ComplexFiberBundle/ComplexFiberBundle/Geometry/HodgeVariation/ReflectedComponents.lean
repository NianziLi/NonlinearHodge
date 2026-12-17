import ComplexFiberBundle.Geometry.Energy.HarmonicEnergyExtension
import ComplexFiberBundle.Geometry.HodgeVariation.SignedHitchinMetric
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

open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue

variable {S : HiggsData J} {a b : Hol J}

/-- Reflection exchanges the relative metric with its inverse. -/
def Reflects (P R S : HiggsData J) :=
  ∀ i z, z ∈ (j.e i).target → ∀ x,
    S.dag i z x = P.dag i z (R.dag i z (P.dag i z x))

variable (h : Reflects P R S)
include h

theorem Reflects.intertwine {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target) (x : L) :
    changeOp P R i z (S.dag i z x) = R.dag i z (changeOp P R i z x) := by
  simp only [change_apply,h i z hz,dag_square]

theorem Reflects.reverse {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target) :
    changeOp S P i z = changeOp P R i z := by
  ext x
  simp only [change_apply,h i z hz,dag_square]

theorem Reflects.reversed_dbar (ha : SymmetricPart (oppositeData P) R a)
    {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target) (x : L) :
    let Q := changeOp S P i z
    let v := R.dag i z (a.val i z)
    let u := adjointPart P i z
    DbarAt (fun w => changeOp S P i w x) z (⁅v+v+u,Q x⁆ + Q ⁅u,x⁆) := by
  intro Q v u
  have e := ha i z hz x
  simp only [dagger_negative,sub_neg_eq_add,neg_lie,map_neg] at e
  intro l
  rw [show Q = changeOp P R i z from h.reverse hz]
  obtain ⟨d,hd,he⟩ := e l
  refine ⟨d,hd.congr_of_eventuallyEq ?_,he⟩
  filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
  rw [h.reverse hw]
  rfl

/-- Compare the two Hermitian parts in reflected compact reductions.
The derivative of the relative metric enters through both symmetric-part equations. -/
theorem Reflects.fields [IsKilling ℂ L] (ha : SymmetricPart (oppositeData P) R a)
    (hb : SymmetricPart P S b)
    {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target) :
    changeOp P R i z (b.val i z) = -a.val i z ∧
      changeOp P R i z (S.dag i z (b.val i z)) = -R.dag i z (a.val i z) := by
  let u := adjointPart P i z
  let v := R.dag i z (a.val i z)
  let t := S.dag i z (b.val i z)
  let Q := changeOp S P i z
  have he : (v + Q t) + u = u := by
    refine corrected hb (central_symmetric P) hz ?_
    intro x
    have h₀ := h.reversed_dbar ha hz x
    change DbarAt _ _ (⁅v+v+u,Q x⁆ + Q ⁅u,x⁆) at h₀
    change DbarAt _ _ (⁅v+Q t+u+(v+Q t+u)-u,Q x⁆ - Q ⁅t+t-u,x⁆)
    convert h₀ using 1
    simp only [Q,add_lie,sub_lie,map_add,map_sub,change_bracket S P i z hz]
    abel
  have et : changeOp P R i z (S.dag i z (b.val i z)) = -v := by
    rw [← h.reverse hz]
    exact eq_neg_of_add_eq_zero_right (add_right_cancel (he.trans (zero_add u).symm))
  refine ⟨?_,et⟩
  rw [h.intertwine hz] at et
  apply (R.dag i z).injective
  rw [map_neg]
  exact et

end Harmonic
end Reduction
end Dirichlet
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
