import ComplexFiberBundle.Geometry.HodgeVariation.DifferentialFlatFamilies
import ComplexFiberBundle.Algebra.LieGroups.AnalyticCartanModel
import ComplexFiberBundle.Analysis.HarmonicMaps.CartanExponentialCalculus
import ComplexFiberBundle.Geometry.FlatBundles.HolomorphicMonodromy

noncomputable section

open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Pointwise
open NonlinearHodge.PaperGeometry MultiComplexRegularity
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Algebra.LieGroups.CartanConjugation
open ComplexFiberBundle.Analysis.HarmonicMaps.Cartan

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G : Type*} [Group G] [TopologicalSpace G] (L : LieCharts G)

/-- Use precisely the given coordinates, including their values at the centres. -/
abbrev charts : ChartedSpace (Coord L.dim) G where
  atlas := range L.coord
  chartAt := L.coord
  mem_chart_source := L.mem
  chart_mem_atlas := fun x => ⟨x,rfl⟩

theorem regular : letI := L.charts; IsManifold 𝓘(ℂ,Coord L.dim) ∞ G := by
  let := L.charts
  apply isManifold_of_contDiffOn
  rintro a b ⟨x,rfl⟩ ⟨y,rfl⟩
  let t := (L.coord x).symm.trans (L.coord y)
  have hd : DifferentiableOn ℂ t t.source := L.compatible x y
  have ha := differentiableOn_analyticOnNhd t.open_source hd
  simpa only [t,mfld_simps] using (ha.contDiffOn t.open_source.uniqueDiffOn (n := ∞))

theorem analytic : letI := L.charts; LieGroup 𝓘(ℂ,Coord L.dim) ⊤ G := by
  let := L.charts
  have := L.regular
  apply (analyticModel L.dim G ?_ ?_).2
  · rintro ⟨x,y⟩
    exact ⟨L.contMul.continuousAt.continuousWithinAt,(L.holMul x y).differentiableWithinAt⟩
  · intro x
    exact ⟨L.contInv.continuousAt.continuousWithinAt,(L.holInv x).differentiableWithinAt⟩

variable [IsTopologicalGroup G] [ConnectedSpace G] [T2Space G]

include L in
/-- In a connected group the powers of a single compact neighbourhood cover G. -/
theorem countable : SecondCountableTopology G := by
  let := L.charts
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (Coord L.dim) G
  obtain ⟨U,hc,ho⟩ := exists_compact_mem_nhds (1 : G)
  have cov : ∀ x : G, ∃ n : ℕ, x ∈ U ^ n := by
    apply generate (fun x : G => ∃ n : ℕ, x ∈ U ^ n) ⟨0,by simp⟩
    filter_upwards [ho] with a ha
    rintro b ⟨n,hb⟩
    exact ⟨n+1,by rw [pow_succ']; exact Set.mul_mem_mul ha hb⟩
  have hpow : ∀ n : ℕ, IsCompact (U ^ n) := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact isCompact_singleton
    | succ n ih => rw [pow_succ]; exact ih.mul hc
  have : SigmaCompactSpace G := ⟨fun n : ℕ => U ^ n, hpow,
    eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr (cov x)⟩
  exact ChartedSpace.secondCountable_of_sigmaCompact (Coord L.dim) G

/-- The complex manifold underlying the given coordinate presentation. -/
abbrev manifold {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [ConnectedSpace H] [T2Space H] (M : LieCharts H) :
    ComplexManifold.{0} :=
  letI := M.charts
  letI := M.analytic
  letI := M.countable
  .mk H (Coord M.dim)

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.LieCharts
end
