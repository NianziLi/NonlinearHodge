import ComplexFiberBundle.Geometry.HodgeVariation.FiniteSliceTangent

noncomputable section
open Complex LieAlgebra Set Filter
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal.FiniteSlices
open Unramified Marked.FamilyParam LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
  [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}
  {Y E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {B : Type*} [TopologicalSpace B]


/-- First-order data at a center, with the curve, adjoint frames and
configuration coordinates allowed to vary with the center. -/
structure CenterTangent (O : FiniteSlices Y) (i : O.I) (p : Y → B) (N : ComplexBase B) where
  X : Type*
  [top : TopologicalSpace X]
  [sep : T2Space X]
  [compact : CompactSpace X]
  ι : Type*
  L : Type*
  [lr : LieRing L]
  [la : LieAlgebra ℂ L]
  [fd : FiniteDimensional ℂ L]
  j : CurveAtlas X ι
  J : AdjointFrames j L
  P : HiggsData J
  D : PrincipalJet J
  M : HitchinConnection P D
  E : Type*
  [nag : NormedAddCommGroup E]
  [ns : NormedSpace ℂ E]
  σ : Coord (O.d i) → E
  data : O.TangentData i p N M σ
  hs : Function.Surjective (fderiv ℂ (O.baseExpression i p N) 0)

variable [T2Space X] [CompactSpace X] (O : FiniteSlices Y) (i : O.I)
    {p : Y → B} {N : ComplexBase B}
    {M : HitchinConnection P D} {σ : Coord (O.d i) → E}

def centerOfSubmersion (t : O.TangentData i p N M σ)
    (hs : Function.Surjective (fderiv ℂ (O.baseExpression i p N) 0)) :
    O.CenterTangent i p N where
  X := X
  ι := ι
  L := L
  j := j
  J := J
  P := P
  D := D
  M := M
  E := E
  σ := σ
  data := t
  hs := hs

def centerTangent (t : O.TangentData i p N M σ)
    (hst : ∀ s : Sec J, gaugeD P s = 0 → s = 0) :
    O.CenterTangent i p N :=
  O.centerOfSubmersion i t (t.onto hst)

theorem CenterTangent.regular (t : O.CenterTangent i p N)
    (ho : O.OverlapHol) (hp : N.plots (O.dom i) (p ∘ O.w i))
    {V : Type*} (f : V → Y) (hi : Function.Injective f)
    (hf : ∀ y, y ∈ range f ↔ p y = p (O.label i 0))
    {v : V} (hv : f v = O.label i 0)
    (good : RegularPoint (Saturated (inducedPlots O.maps f)) v) :
    Function.Surjective (fderiv ℂ (O.baseExpression i p N) 0) ∧
    (∃ W ∈ 𝓝 (O.center i), InjOn (O.w i) W) ∧
    RegularPoint (Saturated O.maps) (O.label i 0) := by
  cases t
  exact TangentData.smooth (by assumption) (by assumption) ho hp f hi hf hv good

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal.FiniteSlices
end
