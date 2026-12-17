import ComplexFiberBundle.Geometry.HodgeVariation.ExponentialUniformizers

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
open DeRhamCharts Marked Marked.Block JointReal Unramified
open SurfaceMarking SurfaceMarking.RadialMark SurfaceMarking.MarkedAtlas
open DiskParametrix DiskParametrix.ProductComparison DiskParametrix.DiskMotion.Cover.Embeddings
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open DeRhamCharts.DifferentialModuli.Comparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v w l s v₁ v₂ v₃ v₄

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [T2Space S] [CompactSpace S]
    {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {g : ℕ} {H : Charts G Z η} {e : η}

local instance : ChartedSpace SurfaceMarking.Plane S := smoothCharts S

variable {o : SurfaceOrientation S} (A : UnifiedDiskPatch.{s,s} o g)
    (a : ComplexAtlas S) (hG : ComplexSemisimple H e)

local notation "A₀" => (A.R.familyCharts A.m)
local notation "F₀" => (ℂ × Z)

local notation "N₀" => (manifoldBase A.R.base (3*g-3))

variable (δ : Model.Index.{u,v,w} (surfaceAtlas a) hG)
  (O : FiniteSlices.{l} (ambient hG (A.R.familyCharts A.m) δ))

/-- The centered finite charts used to describe the complex structure of
the marked joint quotient. Fixed fibers are specified on the covered part
only. The differential at a smooth fiber point is read in a configuration
chart, before quotienting by its stabilizer. -/
structure JointAtlas : Prop where
  overlap : O.OverlapHol
  centered : O.Centered
  fixed : FixedCurveCharts hG A₀ δ O
  tangent : ∀ z : dst hG A₀ δ, ∃ i, O.label i 0 = forget hG A₀ δ z ∧
    Nonempty (FiniteSlices.CenterTangent.{_,_,v₁,_,v₂,v₃,v₄} O i Sigma.fst N₀)
  exp : ExponentialAtlas A a (Model.representative δ) O N₀

theorem JointAtlas.charts [Nonempty S] (hg : HasGenus S g) (h2 : 2 ≤ g)
    (h : JointAtlas.{u,v,w,l,s,v₁,v₂,v₃,v₄} A a hG δ O) :
    CenterCharts.{u,v,w,v₁,v₂,v₃,v₄} hG A₀ δ O N₀ :=
  centerCharts_of_submersion hG A₀ δ O h.overlap h.centered h.fixed h.tangent
    (center_families A a hG (Model.representative δ) O N₀ hg h2 (A.R.relative A.m) h.exp)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
