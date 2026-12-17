import ComplexFiberBundle.Geometry.ChernConnections.AssociatedChernConnection
import ComplexFiberBundle.Geometry.HiggsBundles.ConjugateHiggsForm

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Definition411

open ComplexFiberBundle.Geometry.ChernConnections.Assoc423
open NzLean.NonlinearHarmonicMetrics.Definition55
open NzLean.NonlinearHarmonicMetrics.Definition56

namespace ComplexFiberBundle.Geometry.HiggsBundles.Assoc58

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

local notation "IS" => 𝓘(ℝ,S.model)
local notation "IY" => 𝓘(ℝ,Y.model)
local notation "IX" => 𝓘(ℝ,X.model)
local notation "IP" => (ModelWithCorners.prod IS IY)
local notation "TS" => (ModelWithCorners.tangent IS)
local notation "TY" => (ModelWithCorners.tangent IY)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "FJ" => 𝓘(ℝ,K)
local notation "IR" => 𝓘(ℝ,D)
local notation "JY" => 𝓘(ℂ,Y.model)
local notation "JS" => 𝓘(ℂ,S.model)
local notation "JH" => 𝓘(ℂ,H.model)
local instance inducedReal (M : ComplexManifold.{0}) :
    IsManifold 𝓘(ℝ,M.model) ∞ M.carrier :=
  Submersion.underlyingRealManifold (E := M.model) (X := M.carrier)


/-- A system of reduced frames with a chart over each base point. -/
structure Cover (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : ReductionAtlas π C D R) where
  F : S.carrier → ReducedFrame Q i
  covers : ∀ s, s ∈ (F s).chart.base

def Cover.canonical (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : ReductionAtlas π C D R) : Cover Q i :=
  ⟨fun s => (reduced_covers Q i s).choose,fun s => (reduced_covers Q i s).choose_spec⟩

def Cover.patch (U : Cover Q i) (j : S.carrier) : Set S.carrier :=
  (U.F j).chart.base

def Cover.e (U : Cover Q i) (j s : S.carrier) : Y.carrier ≃ Y.carrier :=
  transition (U.F j).chart (U.F s).chart s

/-- The fibre over s is represented in its centred frame, the actual
chart indexed by j then has fibre map e j s. -/
structure UnitaryModel (S Y : ComplexManifold.{0}) where
  patch : S.carrier → Set S.carrier
  patchOpen : ∀ j, IsOpen (patch j)
  covers : ∀ j, j ∈ patch j
  e : S.carrier → S.carrier → Y.carrier ≃ Y.carrier
  fiberSmooth : ∀ j s, s ∈ patch j → RealDiffeomorphism Y Y (e j s)
  overlaps : ∀ j l, ∃ t : S.carrier × Y.carrier → Y.carrier,
    SmoothChange S Y (patch j ∩ patch l) t ∧
    ∀ s, s ∈ patch j → s ∈ patch l → ∀ y, t (s,y) = e l s ((e j s).symm y)
  smoothJ : ∀ (j : S.carrier) (p : Y.carrier) (a : Y.model),
    SmoothCoordinate S Y (patch j) p (E := Y.model)
      (fun s _ z => productJ Y Y (e j s) p z a)
  hol : ∀ j s, s ∈ patch j → MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (e j s)
  holInv : ∀ j s, s ∈ patch j → MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (e j s).symm

def UnitaryModel.family (M : UnitaryModel S Y) (hne : S.carrier → Nonempty Y.carrier) :
    ComplexFamily S where
  baseFinite := inferInstance
  fiber _ := Y
  fiberFinite _ := inferInstance
  fiberNonempty := hne
  typical := Y
  typicalFinite := inferInstance
  patch := M.patch
  patchOpen := M.patchOpen
  covers := M.covers
  trivialize j s _ := M.e j s
  fiberSmooth := fun j s h => M.fiberSmooth j s h
  overlaps := M.overlaps
  smoothJ := M.smoothJ

def adK (_C : CompactLieInclusion H.model K H.carrier J) (k : J) : K →L[ℝ] K :=
  tangentD ℝ K K (fun u : J => k * u * k⁻¹) 1

def adG (C : CompactLieInclusion H.model K H.carrier J) (k : J) :
    H.model →L[ℂ] H.model :=
  tangentD ℂ H.model H.model (fun u : H.carrier => C.hom k * u * (C.hom k)⁻¹) 1

def Isometric (C : CompactLieInclusion H.model K H.carrier J)
    (w : SuspendedMetric.Tensor Y) : Prop :=
  ∀ (k : J) (y : Y.carrier) (u v : Y.model),
    let d := tangentD ℂ Y.model Y.model (fun z : Y.carrier => C.hom k • z) y
    w.eval (C.hom k • y,d u,d v) = w.eval (y,u,v)

end ComplexFiberBundle.Geometry.HiggsBundles.Assoc58
end
