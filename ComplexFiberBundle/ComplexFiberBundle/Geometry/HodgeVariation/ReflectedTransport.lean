import ComplexFiberBundle.Geometry.HodgeVariation.ReflectedClosed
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

variable {S : HiggsData J} {a b A B : Hol J}
  (h : Reflects P R S)
  (ha : SymmetricPart (oppositeData P) R a) (hb : SymmetricPart P S b)
  (he : ∀ i z, z ∈ (j.e i).target →
    changeOp P R i z (B.val i z) = -A.val i z)

include h ha hb he

/-- The relative change of compact reduction transports the covariant
(0,1)-derivative, including the derivative of the change itself. -/
theorem Reflects.transport [IsKilling ℂ L] {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target)
    {x y : L} (hx : DbarAt (A.val i) z x) (hy : DbarAt (B.val i) z y) :
    changeOp P R i z (y + ⁅connectionBar P S b i z,B.val i z⁆) =
      -(x + ⁅connectionBar (oppositeData P) R a i z,A.val i z⁆) := by
  let u := adjointPart P i z
  let v := R.dag i z (a.val i z)
  let Q := changeOp P R i z
  let Z := (bracketLin L (v+v+u)).comp Q + Q.comp (bracketLin L u)
  have hz' : ∀ t : L, DbarAt (fun w => changeOp P R i w t) z (Z t) := by
    intro t
    have e := ha i z hz t
    simp only [dagger_negative,sub_neg_eq_add,neg_lie,map_neg] at e
    exact e
  have h₀ := dbar_apply (f := changeOp P R i) (g := Z) (y := B.val i) hz' hy
  have h₁ : DbarAt (fun w => changeOp P R i w (B.val i w)) z (-x) := by
    intro l
    have hh := (hx l).scale (-1)
    rw [neg_mul,one_mul,← map_neg] at hh
    obtain ⟨d,hd,ed⟩ := hh
    refine ⟨d,hd.congr_of_eventuallyEq ?_,ed⟩
    filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
    rw [he i w hw,map_neg,neg_mul,one_mul]
  have ht := dbarUnique P h₀ h₁
  change Q y + (⁅v+v+u,Q (B.val i z)⁆ + Q ⁅u,B.val i z⁆) = -x at ht
  rw [← eq_sub_iff_add_eq] at ht
  simp only [connectionBar,dagger_negative,map_add,sub_lie,map_sub,change_bracket P R i z hz,
    (h.fields ha hb hz).2,he i z hz]
  change Q y + _ = _
  rw [ht]
  simp only [Q,u,v,change_bracket P R i z hz,he i z hz,lie_neg,neg_lie,add_lie]
  abel

theorem Reflects.closed (C : HitchinConnection P D)
    (hc : Closed (oppositeConnection C) R a A) [Nonempty X] :
    Closed C S b B := by
  let _ := killing C
  apply closed_of_anti C hb
  intro i z hz
  obtain ⟨x,hx,hanti⟩ := anti_derivative (oppositeConnection C) ha hc hz
  obtain ⟨y,hy⟩ := Smooth.dbar (f := B.val i) (B.property.2.1 i z hz)
  have e := h.transport ha hb he hz hx hy
  refine ⟨y,hy,?_⟩
  apply (R.dag i z).injective.comp (P.dag i z).injective
  change changeOp P R i z (S.dag i z _) = changeOp P R i z (-_)
  rw [h.intertwine hz,map_neg,e,map_neg,hanti]

end Harmonic
end Reduction
end Dirichlet
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
