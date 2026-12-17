import ComplexFiberBundle.Geometry.Energy.HarmonicEnergyExtension

noncomputable section

open LieAlgebra
open scoped ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.CompactReductionLog

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Dirichlet.Reduction.Harmonic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {D : PrincipalJet J}

variable {Y κ : Type*} [TopologicalSpace Y] {j' : CurveAtlas Y κ} {J' : AdjointFrames j' L}

/-- Construct the compact reduction with specified smooth compact frames,
using the Cartan involution and invariant form of the model reduction. -/
theorem choice_of_compact_frames (P : HiggsData J)
    (R : CompactReduction J') (hp : R.pair = P.reduction.pair)
    (F : ι → ℂ → (L ≃ₗ[ℂ] L))
    (hs : ∀ i z, z ∈ (j.e i).target → ∀ (v : L) (l : L →ₗ[ℂ] ℂ),
      ContDiffAt ℝ ∞ (fun w => l (F i w v)) z)
    (hi : ∀ i z, z ∈ (j.e i).target → ∀ (v : L) (l : L →ₗ[ℂ] ℂ),
      ContDiffAt ℝ ∞ (fun w => l ((F i w).symm v)) z)
    (hl : ∀ i z, z ∈ (j.e i).target → ∀ u v, F i z ⁅u,v⁆ = ⁅F i z u,F i z v⁆)
    (hb : ∀ i z, z ∈ (j.e i).target → ∀ u v, R.pair (F i z u) (F i z v) = R.pair u v)
    (hg : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source → ∀ u,
      R.cartan ((F i (j.e i x)).symm (J.g i k x (F k (j.e k x) u))) =
        (F i (j.e i x)).symm (J.g i k x (F k (j.e k x) (R.cartan u)))) :
    ∃ K : Choices P, ∀ i z, z ∈ (j.e i).target → ∀ v,
      (alter P K).dag i z (F i z v) = F i z (-R.cartan v) := by
  let T : CompactReduction J := {
    pair := R.pair
    symmetric := R.symmetric
    adInvariant := R.adInvariant
    cartan := R.cartan
    square := R.square
    cartanLie := R.cartanLie
    cartanReal := R.cartanReal
    positive := R.positive
    frame := F
    frameSmooth := hs
    inverseSmooth := hi
    frameLie := hl
    framePair := hb
    transitionPair := by rw [hp]; exact P.reduction.transitionPair
    compactTransition := hg }
  refine ⟨⟨T,hp⟩,?_⟩
  intro i z _ v
  change F i z (-R.cartan ((F i z).symm (F i z v))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- A Lie algebra automorphism preserves the form supplied by the Hitchin connection. -/
theorem frame_preserves_killing (P : HiggsData J) (C : HitchinConnection P D)
    (E : L ≃ₗ[ℂ] L) (hl : ∀ u v, E ⁅u,v⁆ = ⁅E u,E v⁆) (u v : L) :
    P.reduction.pair (E u) (E v) = P.reduction.pair u v := by
  let A : L ≃ₗ⁅ℂ⁆ L := { E with map_lie' := fun {x y} => hl x y }
  rw [metric_killing C,metric_killing C]
  exact killingForm_of_equiv_apply A u v

/-- When the pair is the Killing form, bracket preservation suffices. -/
theorem choice_of_killing_frames (P : HiggsData J) (C : HitchinConnection P D)
    (R : CompactReduction J') (hp : R.pair = P.reduction.pair)
    (F : ι → ℂ → (L ≃ₗ[ℂ] L))
    (hs : ∀ i z, z ∈ (j.e i).target → ∀ (v : L) (l : L →ₗ[ℂ] ℂ),
      ContDiffAt ℝ ∞ (fun w => l (F i w v)) z)
    (hi : ∀ i z, z ∈ (j.e i).target → ∀ (v : L) (l : L →ₗ[ℂ] ℂ),
      ContDiffAt ℝ ∞ (fun w => l ((F i w).symm v)) z)
    (hl : ∀ i z, z ∈ (j.e i).target → ∀ u v, F i z ⁅u,v⁆ = ⁅F i z u,F i z v⁆)
    (hg : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source → ∀ u,
      R.cartan ((F i (j.e i x)).symm (J.g i k x (F k (j.e k x) u))) =
        (F i (j.e i x)).symm (J.g i k x (F k (j.e k x) (R.cartan u)))) :
    ∃ K : Choices P, ∀ i z, z ∈ (j.e i).target → ∀ v,
      (alter P K).dag i z (F i z v) = F i z (-R.cartan v) := by
  refine choice_of_compact_frames P R hp F hs hi hl ?_ hg
  intro i z hz u v
  rw [hp]
  exact frame_preserves_killing P C _ (hl i z hz) u v

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Dirichlet.Reduction.Harmonic
