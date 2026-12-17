import ComplexFiberBundle.Geometry.HodgeVariation.OriginalHarmonicSlices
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

namespace RadialCoordinates.Compatible

variable {R : RadialCoordinates A genus L s}
    {κ : Type w} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    (hc : R.Compatible c) (ss : SemisimpleGroup G)
    {Y : bundleLabels A genus L s ss → Type*}
    (χ : ∀ δ : bundleLabels A genus L s ss, ∀ b,
      Marked.GoodFiber (ℂ × Coord d) (rep δ).A (c b) (hodgeGroup L) 1 ≃ Y δ)
    (Hₛ : R.actualCenter ss ≃ FiberSpace L (curveCoordinates A) s)

open ComplexFiberBundle.Geometry.PeriodMaps.CompactFamilyCharts

open RelativeJoint.Coordinates
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

/-- The value of the energy of a marked flat class is read from any
smooth representative in the compatible holomorphic atlas. -/
def SignedNorm (K : Subgroup G) (σ : Cartan L K)
    (E : SmoothPart L (curveCoordinates A) → ℝ) : Prop :=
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
      E x = fixedNorm N P

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end

