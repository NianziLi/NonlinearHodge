import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamDifferential
import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleRealAnalyticInverse

/-! # Real analytic de Rham comparison in the original Dolbeault charts

Analyticity of one flat fiber coordinate near each point is sufficient.
The base coordinate is the holomorphic projection. The inverse is obtained
from bijectivity of the already identified real differential.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

open FlatCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2500000

universe u v w

/-- A map holomorphic on a neighborhood is real analytic at its center. -/
theorem realAnalyticAt_of_eventually_holomorphic
    {E L M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedSpace ℂ L] [IsScalarTower ℝ ℂ L]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ L]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]
    [TopologicalSpace N] [ChartedSpace L N] [IsManifold 𝓘(ℂ,L) 1 N]
    {f : M → N} {x : M} (h : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,L) f y) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,L) ω f x := by
  letI := FiniteDimensional.complete ℂ L
  let a := chartAt E x
  let b := chartAt L (f x)
  have ha : x ∈ a.source := mem_chart_source _ _
  have hb : f x ∈ b.source := mem_chart_source _ _
  have hf := h.self_of_nhds.continuousAt
  have near : Tendsto a.symm (𝓝 (a x)) (𝓝 x) := a.symm_map_nhds_eq ha |>.le
  let g := b ∘ f ∘ a.symm
  have dg : ∀ᶠ z in 𝓝 (a x), DifferentiableAt ℂ g z := by
    filter_upwards [a.open_target.mem_nhds (a.map_source ha), near.eventually h,
      near.eventually (hf.eventually_mem (b.open_source.mem_nhds hb))] with z hz hd hz'
    have da := (mdifferentiable_chart (I := 𝓘(ℂ,E)) x).mdifferentiableAt_symm hz
    have db := (mdifferentiable_chart (I := 𝓘(ℂ,L)) (f x)).mdifferentiableAt hz'
    exact mdifferentiableAt_iff_differentiableAt.mp ((db.comp _ hd).comp _ da)
  obtain ⟨U,hu,ho,hx⟩ := eventually_nhds_iff.mp dg
  have hil : DifferentiableOn ℂ g U := fun z hz => (hu z hz).differentiableWithinAt
  have hg : ContDiffAt ℂ ω g (a x) :=
    (MultiComplexRegularity.differentiableOn_analyticOnNhd ho hil (a x) hx).contDiffAt
  apply contMDiffAt_iff.mpr
  exact ⟨hf, by simpa [g,a,b,mfld_simps] using
    (hg.restrict_scalars ℝ).contDiffWithinAt (s := Set.range 𝓘(ℝ,E))⟩

namespace DeRhamComparison

variable {S X Y : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {ι : Type w} {κ : Type u} {a : VariationAtlas.{u,v,w} D ι}
  {π : X.carrier → S.carrier}
  {τ : ∀ z, TangentSequence.HorizontalLift (E := X.model) (B := S.model) π z}
  {A : HorizontalProducts X S Y π τ κ}
  (G : DeRhamComparison a A) (h : a.SmoothPatches)

local notation "ID" => 𝓘(ℝ,D.total.model)
local notation "IS" => 𝓘(ℝ,S.model)
local notation "IY" => 𝓘(ℝ,Y.model)
local notation "IX" => 𝓘(ℝ,X.model)
local notation "IP" => (ModelWithCorners.prod IS IY)

/-- The selected flat chart may depend on the point. -/
def AnalyticFiberCoordinates : Prop :=
  ∀ x : D.total.carrier, ∃ j : κ, D.projection x ∈ (A.chart j).baseSet ∧
    ContMDiffAt ID IY ω (fun y => (A.chart j (G.comparison y)).2) x

private theorem inverse_chart_analytic (j : κ) (z : S.carrier × Y.carrier)
    (hz : z ∈ (A.chart j).target) :
    ContMDiffAt IP IX ω (A.chart j).toOpenPartialHomeomorph.symm z := by
  letI : ChartedSpace (S.model × Y.model) (S.carrier × Y.carrier) :=
    inferInstanceAs (ChartedSpace (ModelProd S.model Y.model) (S.carrier × Y.carrier))
  letI : IsManifold 𝓘(ℂ,S.model × Y.model) 1 (S.carrier × Y.carrier) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℂ,S.model)) (I' := 𝓘(ℂ,Y.model)) S.carrier Y.carrier
  rw [← modelWithCornersSelf_prod]
  apply realAnalyticAt_of_eventually_holomorphic
  rw [modelWithCornersSelf_prod]
  filter_upwards [(A.chart j).open_target.mem_nhds hz] with t ht
  exact A.inverse j t ht

/-- The flat product recovers the comparison from its two real analytic components. -/
theorem comparison_analytic (hc : G.AnalyticFiberCoordinates) :
    ContMDiff ID IX ω G.comparison := by
  intro x
  obtain ⟨j,hj,hy⟩ := hc x
  let e := (A.chart j).toOpenPartialHomeomorph
  let m : D.total.carrier → S.carrier × Y.carrier :=
    fun y => (D.projection y,(A.chart j (G.comparison y)).2)
  have hp : ContMDiffAt ID IS ω D.projection x :=
    realAnalyticAt_of_eventually_holomorphic (Eventually.of_forall D.projection.holomorphic)
  have hm : ContMDiffAt ID IP ω m x := hp.prodMk hy
  have ht : m x ∈ e.target := (A.chart j).mem_target.mpr hj
  apply ((inverse_chart_analytic (A := A) j (m x) ht).comp x hm).congr_of_eventuallyEq
  filter_upwards [hp.continuousAt ((A.chart j).open_baseSet.mem_nhds hj)] with y hy'
  have hs : G.comparison y ∈ (A.chart j).source :=
    (A.chart j).mem_source.mpr (by rw [G.over]; exact hy')
  have eq : e (G.comparison y) = m y :=
    Prod.ext (((A.chart j).proj_toFun _ hs).trans (G.over y)) rfl
  exact (e.left_inv hs).symm.trans (congrArg e.symm eq)

/-- The test with a single chart at each point is also necessary. -/
theorem comparison_analytic_iff : ContMDiff ID IX ω G.comparison ↔ G.AnalyticFiberCoordinates := by
  refine ⟨?_, G.comparison_analytic⟩
  intro hg x
  let j := A.indexAt (D.projection x)
  have hx : D.projection x ∈ (A.chart j).baseSet := A.covers _
  refine ⟨j, hx, ?_⟩
  have hs : G.comparison x ∈ (A.chart j).source :=
    (A.chart j).mem_source.mpr (by rw [G.over]; exact hx)
  have hd : ContMDiffAt IX IY ω (fun z => (A.chart j z).2) (G.comparison x) := by
    apply realAnalyticAt_of_eventually_holomorphic
    filter_upwards [(A.chart j).open_source.mem_nhds hs] with z hz
    exact mdifferentiableAt_snd.comp z (A.forward j z hz)
  exact hd.comp x (hg x)

/-- The inverse is real analytic as a consequence of the differential
comparison. This uses the original real structure on the Dolbeault space. -/
def analyticComparison (hc : G.AnalyticFiberCoordinates) :
    Diffeomorph ID IX D.total.carrier X.carrier ω :=
  realComparisonOfBijectiveDifferential D.total X G.comparison le_top G.comparison.bijective
    (G.comparison_analytic hc) (G.differential_bijective h)

theorem analyticComparison_apply (hc : G.AnalyticFiberCoordinates) (x : D.total.carrier) :
    G.analyticComparison h hc x = G.comparison x := rfl

theorem analyticComparison_over (hc : G.AnalyticFiberCoordinates) (x : D.total.carrier) :
    π (G.analyticComparison h hc x) = D.projection x := G.over x

theorem analyticComparison_symm_apply (hc : G.AnalyticFiberCoordinates) (z : X.carrier) :
    (G.analyticComparison h hc).symm z = G.comparison.symm z := by
  apply G.comparison.injective
  exact ((G.analyticComparison h hc).apply_symm_apply z).trans
    (G.comparison.apply_symm_apply z).symm

include h in
theorem inverse_analytic (hc : G.AnalyticFiberCoordinates) :
    ContMDiff IX ID ω G.comparison.symm := by
  rw [← funext (G.analyticComparison_symm_apply h hc)]
  exact (G.analyticComparison h hc).symm.contMDiff

end DeRhamComparison

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
