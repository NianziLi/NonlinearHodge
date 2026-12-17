import ComplexFiberBundle.Geometry.HodgeVariation.FiniteSliceProjection
import ComplexFiberBundle.Geometry.HodgeVariation.SliceOrbifoldRegular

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

/-- First-order data in one centered slice. The Hitchin connection and
the map into the configuration chart are explicit indices. The differential
is read from that same map before passing to semiharmonic classes. -/
structure TangentData (O : FiniteSlices Y) (i : O.I) (p : Y → B) (N : ComplexBase B)
    (M : HitchinConnection P D) (σ : Coord (O.d i) → E) where
  r : E →ₗ[ℂ] JointArray ι L
  d : Coord (O.d i) ≃ₗ[ℂ] SemiharmonicTangent M
  k : Coord (N.dim (p (O.label i 0))) ≃ₗ[ℂ] BaseTangent j
  hσ : DifferentiableAt ℝ σ 0
  hd : SliceDifferential M d σ r
  he : O.EquivariantAtCenter i σ r P
  hk : ∀ x, k (fderiv ℂ (O.baseExpression i p N) 0 x) = tangentProjection M (d x)

variable [T2Space X] [CompactSpace X]
    {O : FiniteSlices Y} {i : O.I} {p : Y → B} {N : ComplexBase B}
    {M : HitchinConnection P D} {σ : Coord (O.d i) → E}

theorem TangentData.onto (t : O.TangentData i p N M σ)
    (hst : ∀ s : Sec J, gaugeD P s = 0 → s = 0) :
    Function.Surjective (fderiv ℂ (O.baseExpression i p N) 0) :=
  O.projection_onto M i t.d p N hst t.k t.hk

theorem TangentData.smooth (t : O.TangentData i p N M σ)
    (hs : Function.Surjective (fderiv ℂ (O.baseExpression i p N) 0))
    (ho : O.OverlapHol) (hp : N.plots (O.dom i) (p ∘ O.w i))
    {V : Type*} (f : V → Y) (hi : Function.Injective f)
    (hf : ∀ y, y ∈ range f ↔ p y = p (O.label i 0))
    {v : V} (hv : f v = O.label i 0)
    (good : RegularPoint (Saturated (inducedPlots O.maps f)) v) :
    Function.Surjective (fderiv ℂ (O.baseExpression i p N) 0) ∧
    (∃ W ∈ 𝓝 (O.center i), InjOn (O.chart i).w W) ∧
    RegularPoint (Saturated O.maps) (O.label i 0) := by
  have hi' := O.local_inj_of_submersion M i t.d σ t.r p N f t.hσ t.hd t.he hp hs hi hf hv good
  exact ⟨hs,hi',O.regular_of_local_inj ho i hi'⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal.FiniteSlices
end
