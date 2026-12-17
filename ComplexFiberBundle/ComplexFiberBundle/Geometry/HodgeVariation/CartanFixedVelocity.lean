import ComplexFiberBundle.Geometry.HodgeVariation.GaugeCartanAdjoint
import ComplexFiberBundle.Geometry.HodgeVariation.DolbeaultSemisimple
import ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
import ComplexFiberBundle.Geometry.HodgeVariation.ChartAdjointAction
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate
open NonlinearHodge.PaperGeometry
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.Algebra.SemisimpleAdjointCovering
open NzLean.Algebra.CompactFormPolarRetraction
open ComplexFiberBundle.Algebra.LieGroups CartanConjugation
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace CompactAdjoint

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [ConnectedSpace G]


/-- Differentiate the actual adjoint action along a curve in K. The
velocity convention uses the original identity chart, with no derivative
of a coordinate change at the identity. -/
theorem fixed_velocity (Λ : LieCharts G) (K : Subgroup G)
    (F : G →* Op (Coord Λ.dim)) (B : Coord Λ.dim →L[ℂ] Op (Coord Λ.dim))
    (hd : HasFDerivAt (fun z => F ((Λ.coord 1).symm z)) B (Λ.coord 1 1))
    (hi : Function.Injective B)
    (C : Coord Λ.dim →L[ℝ] Coord Λ.dim)
    (hs : ∀ x, C (C x) = x)
    (hl : ∀ x y, C (B x y) = B (C x) (C y))
    (hk : ∀ g ∈ K, ∀ y, C (F g y) = F g (C y))
    {x : Coord Λ.dim} (hx : subgroupVelocity Λ.manifold K x) : C x = x := by
  let := Λ.charts
  obtain ⟨c,hc,hK,hsm,hv⟩ := hx
  change HasDerivAt (fun t => Λ.coord 1 (c t)) x 0 at hv
  have hc' : Tendsto c (𝓝 0) (𝓝 (1:G)) := by
    rw [← hc]
    exact hsm.continuous.tendsto 0
  have hd' : HasFDerivAt (fun z => F ((Λ.coord 1).symm z)) B (Λ.coord 1 (c 0)) := by
    rw [hc]
    exact hd
  have df : HasDerivAt (fun t => F (c t)) (B x) 0 := by
    apply ((hd'.restrictScalars ℝ).comp_hasDerivAt 0 hv).congr_of_eventuallyEq
    filter_upwards [hc' ((Λ.coord 1).open_source.mem_nhds (Λ.mem 1))] with t ht
    exact congrArg F ((Λ.coord 1).left_inv ht).symm
  have dy (y : Coord Λ.dim) : HasDerivAt (fun t => F (c t) y) (B x y) 0 :=
    ((ContinuousLinearMap.apply ℂ (Coord Λ.dim) y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 df
  have he (y : Coord Λ.dim) : C (B x y) = B x (C y) := by
    have h : HasDerivAt (fun t => C (F (c t) y)) (C (B x y)) 0 :=
      C.hasFDerivAt.comp_hasDerivAt 0 (dy y)
    exact h.unique ((dy (C y)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => hk _ (hK t) y))
  apply hi
  apply ContinuousLinearMap.ext
  intro y
  have h := (hl x (C y)).symm.trans (he (C y))
  rwa [hs y] at h

end CompactAdjoint

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
