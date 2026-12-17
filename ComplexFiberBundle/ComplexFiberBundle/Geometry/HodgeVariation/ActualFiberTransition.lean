import ComplexFiberBundle.Geometry.HodgeVariation.FixedMetricConfiguration
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.Marked
open Isom
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open RelativeJoint.Coordinates
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open OrbitDefect.BundleTypes
open SmoothModel OrbitDefect.JointReal OrbitDefect.Unramified LinearizedHodge

universe u v w uE uO

variable {X : Type u} {S : Type v} {G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} {s : S}

theorem actual_transition {D : Type*} {plots : Plots D} {U : Set S}
    {N : MarkedNeighborhood A s} {H : D ≃ Part L A U}
    {C : GeometricChart plots} {a : C.D.Pts} {r : S}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts}
    (k : ProductGerm H (flatProduct N L).product C a B b r)
    (D' : QuotientChart L (curveCoordinates A)) (d' : D'.D.Pts)
    (he : chartPoint D' d' = (H (C.c a)).val) :
    let y := H (C.c a)
    let J := fiberCoordinate N L ⟨y.val.val.1,k.mem⟩
    ∃ W, ProductGerm.OverTransition J.symm B D' b d' W := by
  intro y J
  have h : (⟨chartPoint B b,k.chart_base⟩ : FiberSpace L (curveCoordinates A) s) =
      J ⟨y.val,rfl⟩ := Subtype.ext k.center.symm
  exact ProductGerm.fiber_map N J.symm (fiberCoordinate_inv_hol N L ⟨_,k.mem⟩)
    B D' b d' k.chart_base (by rw [h,J.symm_apply_apply]; exact he.symm)

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
