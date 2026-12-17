import ComplexFiberBundle.Geometry.HodgeVariation.IrreducibleHarmonicMap
import ComplexFiberBundle.Geometry.HodgeVariation.DolbeaultSemisimple
import ComplexFiberBundle.Geometry.HodgeVariation.GroupStart
import ComplexFiberBundle.Geometry.HodgeVariation.IrreducibleAdjoint

noncomputable section
open Filter Set
open scoped Manifold Topology ContDiff
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Algebra.LieGroups
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition515
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts
open OrbitDefect

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ConnectedSpace G] [T2Space G] (L : LieCharts G)

/-- Irreducibility excludes parallel adjoint sections in the prescribed
Lie charts. The compact form used to bound the centralizer need not be
chosen in advance. -/
theorem parallel_zero (ss : SemisimpleGroup G)
    {S : Type*} [TopologicalSpace S] [PathConnectedSpace S]
    (a : Connection L S) (s : S → Coord L.dim)
    (hs : ∀ x, ∀ᶠ y in 𝓝 x, adjointAt L.dolbeaultCharts 1 (a.val x y) (s x) = s y) :
    ∀ x, s x = 0 := by
  let := L.charts
  have := L.countable
  have := L.regular
  have := L.analytic
  have : LieGroup 𝓘(ℂ,Coord L.dim) ∞ G := inferInstance
  have hG := L.reductive ss
  obtain ⟨K,hK⟩ := L.compactVelocity ss
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  obtain ⟨V,b,d,hi,hsplit⟩ := compactForm_of_velocity L.manifold K hG hK
  let := b
  let := d
  obtain ⟨hsc,n,A,M,hp,ht,m,hm,hiM,hc,hn⟩ :=
    invariantHadamardEuclideanQuotient V hG K hi hsplit
  let W := EuclideanSpace ℝ (Fin n)
  let := A
  let := M
  have : IsClosed (K : Set G) := hK.1.isClosed
  have hJ := quotientFrame_bijective V (Coord L.dim) K W hi hsplit hp ht
  obtain ⟨U,nu,iu,t,g,_⟩ := cartanMetricOfQuotient V hG K hi hsplit W hp ht m hm hiM hJ hc hn
  apply g.gauge.parallel_zero ss L (L.compatibleCanonical hG) a s
  intro x
  filter_upwards [hs x] with y hy
  rw [L.dolbeaultAdjoint, adjointInChart (cartanExpChart hG).choose
    (cartanExpChart hG).choose_spec.2.1 (cartanExpChart hG).choose_spec.2.2] at hy
  exact hy

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts
end
