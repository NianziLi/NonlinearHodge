import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamGluing
import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamAnalytic

open Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open FlatCharts

namespace NzLean.DeRham

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u v w
attribute [local instance] Submersion.underlyingRealManifold

variable {S X Y : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {ι : Type w} {κ : Type u} {a : VariationAtlas.{u,v,w} D ι}
  {π : X.carrier → S.carrier}
  {τ : ∀ z, TangentSequence.HorizontalLift (E := X.model) (B := S.model) π z}
  {A : HorizontalProducts X S Y π τ κ}

/-- Li–Sheng, arXiv:2602.13838v3, Lemma 6.31, local analytic step.
 The two analytic factors of a single marking germ give
the flat fiber coordinate of the glued comparison. Smooth patches supply
the differential comparison needed for the analytic inverse.
The construction of the moduli spaces and analytic markings for arbitrary
curve families remains a geometric input to Theorem 1.16 (6.32). -/
theorem analyticComparison_of_markedGerms (F : MarkedFiberData a A)
    (hmarked : ∀ x : D.total.carrier,
      ∃ (i : ι) (hx : x ∈ a.domain i) (j : κ),
        D.projection x ∈ (A.chart j).baseSet ∧
        ∃ c : (a.chart i x hx).FiberCoordinate Y,
          ContMDiffAt 𝓘(ℝ,D.total.model) 𝓘(ℝ,(a.chart i x hx).V) ω
            (a.chart i x hx).betti x ∧
          ContMDiffAt 𝓘(ℝ,(a.chart i x hx).V) 𝓘(ℝ,Y.model) ω
            c.φ ((a.chart i x hx).betti x) ∧
          (∀ᶠ y in 𝓝 x, ∀ hy : D.projection y ∈ (A.chart j).baseSet,
            c.readout y = F.label j (D.projection y) hy ⟨y,rfl⟩)) :
    F.glue.AnalyticFiberCoordinates ∧
    ContMDiff 𝓘(ℝ,D.total.model) 𝓘(ℝ,X.model) ω F.glue.comparison ∧
    (a.SmoothPatches →
      ContMDiff 𝓘(ℝ,X.model) 𝓘(ℝ,D.total.model) ω F.glue.comparison.symm) := by
  have hc : F.glue.AnalyticFiberCoordinates := by
    intro x
    obtain ⟨i,hx,j,hj,c,hb,hφ,he⟩ := hmarked x
    refine ⟨j,hj,?_⟩
    -- The readout is the composition of the two analytic factors.
    have hr : ContMDiffAt 𝓘(ℝ,D.total.model) 𝓘(ℝ,Y.model) ω c.readout x :=
      hφ.comp x hb
    -- Restrict the marking identity to the open base patch.
    have near := (D.projection.holomorphic x).continuousAt.eventually_mem
      ((A.chart j).open_baseSet.mem_nhds hj)
    have heq : c.readout =ᶠ[𝓝 x]
        fun y => (A.chart j (F.glue.comparison y)).2 := by
      filter_upwards [he,near] with y ey hy
      exact (ey hy).trans (F.gluedFiber_label j (D.projection y) hy ⟨y,rfl⟩).symm
    exact hr.congr_of_eventuallyEq heq.symm
  exact ⟨hc, F.glue.comparison_analytic hc,
    fun h => F.glue.inverse_analytic h hc⟩

end NzLean.DeRham
