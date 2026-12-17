import ComplexFiberBundle.Geometry.HodgeVariation.MarkedEnergyReading
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.Marked
open Isom
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open SmoothModel OrbitDefect.JointReal OrbitDefect.Unramified LinearizedHodge

universe u v w uE uO

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} {s : S}

open RelativeJoint.Coordinates
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
open ComplexFiberBundle.Geometry.PeriodMaps.CompactFamilyCharts

namespace RadialCoordinates.Compatible

variable {R : RadialCoordinates A genus L s}
    {κ : Type} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    (hc : R.Compatible c) (ss : SemisimpleGroup G)
    (K : Subgroup G) (σ : Cartan L K)
theorem global_signed_norm :
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∀ (x : SmoothPart L (curveCoordinates A)) (hx : x.val.1 ∈ R.N.domain)
      (δ : bundleLabels A genus L s ss)
      (l : CurveAtlas (CurveFiber f s) (κ × ℂ))
      (u : FixedTensor (CurveFiber f s × G) ((Fin 2 → ℝ) × Coord d) (Coord d))
      (U : FramedAtlas (rep δ).A l (hodgeGroup L) u)
      {J : AdjointFrames l (Coord (LieCharts.ofComplex e L).dim)} {P : HiggsData J}
      {I : PrincipalJet J} (C : HitchinConnection P I) (N : Partition l),
      Refines (hc.centerCurve (R.φ ⟨x.val.1,hx⟩)) l Prod.fst →
      fixedPair (rep δ).A (hodgeGroup L) 1 (ℂ × Coord d) u →
      FramedAtlas.SignedFrame U (rep δ).pr hg σ (markedClass R.N x hx) C →
      globalEnergy genus ss K σ x = fixedNorm N P := by
  intro hg inst₁ inst₂ x hx δ l u U J P I C N hl hu hC
  apply energyReading.value
  exact ⟨s,R,κ,c,hc,hx,δ,l,u,U,J,P,I,C,N,hl,hu,hC,rfl⟩

/-- Restore the actual base fiber before evaluating the global energy
of a point in a fixed marked character coordinate. -/
theorem global_fiber_norm (t : S) (ht : t ∈ R.N.domain)
    (y : FiberSpace L (curveCoordinates A) s)
    (δ : bundleLabels A genus L s ss)
    (l : CurveAtlas (CurveFiber f s) (κ × ℂ))
    (u : FixedTensor (CurveFiber f s × G) ((Fin 2 → ℝ) × Coord d) (Coord d))
    (U : FramedAtlas (rep δ).A l (hodgeGroup L) u) :
    let hg := (LieCharts.ofComplex e L).complexSemisimple ss
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∀ {J : AdjointFrames l (Coord (LieCharts.ofComplex e L).dim)} {P : HiggsData J}
      {I : PrincipalJet J} (C : HitchinConnection P I) (N : Partition l),
      Refines (hc.centerCurve (R.φ ⟨t,ht⟩)) l Prod.fst →
      fixedPair (rep δ).A (hodgeGroup L) 1 (ℂ × Coord d) u →
      FramedAtlas.SignedFrame U (rep δ).pr hg σ (flatValue y) C →
      globalEnergy genus ss K σ ((fiberCoordinate R.N L ⟨t,ht⟩).symm y).val = fixedNorm N P := by
  intro hg inst₁ inst₂ J P I C N hl hu hC
  let x := (fiberCoordinate R.N L ⟨t,ht⟩).symm y
  have hx : x.val.val.1 ∈ R.N.domain := x.property.symm ▸ ht
  have he : (⟨x.val.val.1,hx⟩ : ↥R.N.domain) = ⟨t,ht⟩ := Subtype.ext x.property
  have hχ : markedClass R.N x.val hx = flatValue y := by
    rw [markedClass_eq]
    exact congrArg flatValue ((fiberCoordinate R.N L ⟨t,ht⟩).apply_symm_apply y)
  refine hc.global_signed_norm ss K σ x.val hx δ l u U C N ?_ hu ?_
  · rw [he]
    exact hl
  · rw [hχ]
    exact hC

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
