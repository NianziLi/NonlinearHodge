import ComplexFiberBundle.Geometry.ChernConnections.EqualityOfInducedConnections
import ComplexFiberBundle.Geometry.KahlerFibrations.CompatibleUnitaryAtlases

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Definition411

namespace ComplexFiberBundle.Geometry.ChernConnections.Assoc423

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P Y X : ComplexManifold.{0}}
  [Group H.carrier] [MulAction H.carrier Y.carrier]
  {K J D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [T2Space J] [SecondCountableTopology J] [IsManifold 𝓘(ℝ,K) ∞ J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {C : CompactLieInclusion H.model K H.carrier J}
  {i : ReductionAtlas π C D R}
  {Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier}

/-- The infinitesimal action is the negative orbit differential. -/
def tauK (C : CompactLieInclusion H.model K H.carrier J) (Y : ComplexManifold.{0})
    [MulAction H.carrier Y.carrier] : K →ₗ[ℝ] (Y.carrier → Y.model) :=
  LinearMap.pi (fun y : Y.carrier =>
    -(tangentD ℝ K Y.model (fun k : J => C.hom k • y) 1).toLinearMap)

def tauG (H Y : ComplexManifold.{0}) [Group H.carrier] [MulAction H.carrier Y.carrier] :
    H.model →ₗ[ℂ] (Y.carrier → Y.model) :=
  LinearMap.pi (fun y : Y.carrier =>
    -(tangentD ℂ H.model Y.model (fun g : H.carrier => g • y) 1).toLinearMap)

def IsometricAction (C : CompactLieInclusion H.model K H.carrier J)
    (m : KahlerMetric Y.model Y.carrier) : Prop :=
  ∀ (k : J) (y : Y.carrier) (u v : Y.model),
    let d := tangentD ℝ Y.model Y.model (fun z : Y.carrier => C.hom k • z) y
    m.tensor (C.hom k • y) (d u) (d v) = m.tensor y u v

/-- A local section of the compact reduction together with its associated
unitary product chart. The inverse formula fixes the frame on the whole fibre. -/
structure ReducedFrame (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : ReductionAtlas π C D R) where
  chart : FullUnitaryFrame (E := X.model) (B := S.model) (V := Y.model) (Y := Y.carrier) Q.f
  open_base : IsOpen chart.base
  σ : S.carrier → R
  smooth : ContMDiffOn 𝓘(ℝ,S.model) 𝓘(ℝ,D) ∞ σ chart.base
  section_eq : ∀ s ∈ chart.base, i.bundle.proj (σ s) = s
  inv : ∀ s ∈ chart.base, ∀ y : Y.carrier,
    chart.map.symm (s,y) = Q.q (i.inc (σ s),y)

end ComplexFiberBundle.Geometry.ChernConnections.Assoc423
end
