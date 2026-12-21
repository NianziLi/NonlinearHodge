import NonlinearBKNMorphism.Geometry.Mabuchi.ClosedAutomorphismSubgroupInDiff
import NonlinearBKNMorphism.Geometry.Mabuchi.NormalizedMabuchiPullback
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Li–Sheng, arXiv:2602.13838v3, §5, proof of Lemma 5.26, line 2205.

The order-zero tests in the smooth topology give joint continuity of
 evaluation. Consequently the smooth identity component maps into the
compact-open identity component. We then use the homotopy invariance of
periods and the Kähler pullback calculation in `pull_in_class`.
-/

noncomputable section

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics
open NzLean.NonlinearHarmonicMetrics.Definition55 hiding automorphisms
open NzLean.NonlinearHarmonicMetrics.Definition51
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
  (Diffeos ChartTest smoothTopology smoothGenerators automorphisms autIdentity autZero)
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
  (Coord Forms Bihol AutZero H0 pull pull_in_class)
open TopologicalSpace Filter MeasureTheory
open scoped Manifold Topology ContDiff

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.Mabuchi

private def autAsMap (M : ComplexManifold) (g : ↥(automorphisms M)) :
    C(M.carrier, M.carrier) :=
  ⟨fun x => g.val.val x, g.property.1.continuous⟩

/-- The complete family of compact-open smooth tests. The definition of
`inCharts` in `ClosedAutomorphismSubgroupInDiff`, lines 54–56, unfolds
pointwise to `chartExpr`. Thus every positive-order test uses the real
coordinate derivatives of the actual map in the two specified charts.
The equivalence accounts for every generator of the topology used by
`autZero`. -/
private lemma mem_smoothGenerators_iff (M : ComplexManifold)
    (W : Set (Diffeos M)) :
    letI : NormedSpace ℝ M.model := NormedSpace.restrictScalars ℝ ℂ M.model
    let chartExpr (p q : M.carrier) (g : Diffeos M) (z : M.model) :=
      chartAt M.model q (g.val ((chartAt M.model p).symm z))
    W ∈ smoothGenerators M ↔
      ∃ (p q : M.carrier) (K : Set M.carrier),
        IsCompact K ∧ K ⊆ (chartAt M.model p).source ∧
        (ChartTest M q K
          (fun g z => fderiv ℝ (chartExpr p q g) (chartAt M.model p z)) W ∨
         ChartTest M q K (fun g z => chartAt M.model q (g.val z)) W ∨
         ∃ n : ℕ, ChartTest M q K
           (fun g z => iteratedFDeriv ℝ (n + 2) (chartExpr p q g)
             (chartAt M.model p z)) W) := by
  rfl

/-- Forgetting derivatives is continuous for the project's smooth topology. -/
private lemma continuous_autAsMap (M : ComplexManifold) [CompactSpace M.carrier] :
    letI : TopologicalSpace (Diffeos M) := smoothTopology M
    Continuous (autAsMap M) := by
  letI : TopologicalSpace (Diffeos M) := smoothTopology M
  have hev : Continuous (fun p : ↥(automorphisms M) × M.carrier =>
      p.1.val.val p.2) := by
    refine continuous_iff_continuousAt.mpr ?_
    rintro ⟨g, x⟩
    intro U hU
    let y := g.val.val x
    let c := chartAt M.model y
    have hy : y ∈ c.source := mem_chart_source M.model y
    have htarget : c.symm ⁻¹' U ∈ 𝓝 (c y) := by
      have hu : U ∈ 𝓝 (c.symm (c y)) := by
        rw [c.left_inv hy]
        exact hU
      exact c.symm.continuousAt (c.map_source hy) hu
    obtain ⟨V, hVU, hV, hyV⟩ := mem_nhds_iff.mp htarget
    have hv : c ⁻¹' V ∈ 𝓝 y :=
      c.continuousAt hy (hV.mem_nhds hyV)
    have hg : ContinuousAt (fun z : M.carrier => g.val.val z) x :=
      (g.property.1 x).continuousAt
    have hpre : (fun z : M.carrier => g.val.val z) ⁻¹'
        (c.source ∩ c ⁻¹' V) ∈ 𝓝 x :=
      hg (inter_mem (c.open_source.mem_nhds hy) hv)
    have hn := inter_mem ((chartAt M.model x).open_source.mem_nhds
      (mem_chart_source M.model x)) hpre
    obtain ⟨K, hK, hKc, hsub⟩ := exists_mem_nhds_isClosed_subset hn
    let W := {k : Diffeos M | ∀ z ∈ K,
      k.val z ∈ c.source ∧ c (k.val z) ∈ V}
    have hgen : W ∈ smoothGenerators M := by
      refine Iff.mpr (mem_smoothGenerators_iff M W) ?_
      refine ⟨x, y, K, hKc.isCompact, ?_, Or.inr (Or.inl ?_)⟩
      · intro z hz
        exact (hsub hz).1
      · exact ⟨V, hV, rfl⟩
    have hW : IsOpen W := by
      change TopologicalSpace.GenerateOpen (smoothGenerators M) W
      apply TopologicalSpace.GenerateOpen.basic
      exact hgen
    have hgw : g.val ∈ W := fun z hz => (hsub hz).2
    have hp : ContinuousAt
        (fun p : ↥(automorphisms M) × M.carrier => p.1.val) (g, x) :=
      (continuous_subtype_val.comp continuous_fst).continuousAt
    have hq : ContinuousAt
        (fun p : ↥(automorphisms M) × M.carrier => p.2) (g, x) :=
      continuous_snd.continuousAt
    have hw : ∀ᶠ p in 𝓝 (g, x), p.1.val ∈ W := hp (hW.mem_nhds hgw)
    have hk : ∀ᶠ p in 𝓝 (g, x), p.2 ∈ K := hq hK
    change ∀ᶠ p in 𝓝 (g, x), p.1.val.val p.2 ∈ U
    filter_upwards [hw, hk] with p hpW hpK
    obtain ⟨hs, ht⟩ := hpW p.2 hpK
    have hu : c.symm (c (p.1.val.val p.2)) ∈ U := hVU ht
    rw [c.left_inv hs] at hu
    exact hu
  let ev : C(↥(automorphisms M) × M.carrier, M.carrier) :=
    ⟨fun p => p.1.val.val p.2, hev⟩
  exact ev.curry.continuous

/-- Bundle the complex atlas used by the period presentation of H₀. -/
abbrev mabuchiManifold (n : ℕ) (Y : Type) [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [IsManifold 𝓘(ℂ, Coord n) ⊤ Y]
    [T2Space Y] [SecondCountableTopology Y] : ComplexManifold.{0} :=
  { carrier := Y
    model := Coord n
    normModel := inferInstance
    complexModel := inferInstance
    finiteModel := inferInstance
    topology := inferInstance
    charted := inferInstance
    smoothAtlas := inferInstance
    hausdorff := inferInstance
    countableBasis := inferInstance }

variable (n : ℕ) (Y : Type) [TopologicalSpace Y]
  [ChartedSpace (Coord n) Y] [IsManifold 𝓘(ℂ, Coord n) ⊤ Y]
  [T2Space Y] [SecondCountableTopology Y]

private def autBihol (g : ↥(automorphisms (mabuchiManifold n Y))) :
    Bihol n Y where
  e :=
    { toEquiv := g.val.val
      continuous_toFun := g.property.1.continuous
      continuous_invFun := g.property.2.continuous }
  hol := g.property.1
  invHol := g.property.2

/-- The underlying biholomorphism of a member of the smooth identity component. -/
def biholOfAutZero (f : Diffeos (mabuchiManifold n Y))
    (hf : f ∈ autZero (mabuchiManifold n Y)) : Bihol n Y :=
  autBihol n Y ⟨f, by
    obtain ⟨g, _, he⟩ := hf
    rw [← he]
    exact g.property⟩

private lemma autZero_compactOpen [CompactSpace Y]
    (f : Diffeos (mabuchiManifold n Y))
    (hf : f ∈ autZero (mabuchiManifold n Y)) :
    AutZero (biholOfAutZero n Y f hf) := by
  let M := mabuchiManifold n Y
  letI : TopologicalSpace (Diffeos M) := smoothTopology M
  let S := connectedComponent (autIdentity M)
  have hS : IsPreconnected S := by
    apply isPreconnected_connectedComponent
  have hi : autIdentity M ∈ S := by
    apply mem_connectedComponent
  have hc : Continuous (autAsMap M) := continuous_autAsMap M
  refine ⟨autAsMap M '' S, hS.image (autAsMap M) hc.continuousOn, ?_, ?_, ?_⟩
  · rintro v ⟨g, _, rfl⟩
    exact ⟨autBihol n Y g, rfl⟩
  · exact ⟨autIdentity M, hi, rfl⟩
  · have hm : ∃ g : ↥(automorphisms M), g ∈ S ∧ g.val = f := hf
    obtain ⟨g, hg, hgf⟩ := hm
    refine ⟨g, hg, ?_⟩
    subst f
    rfl

/-- Every element of Aut₀(Y) preserves the space of Kähler forms in the
reference class. The predicate `H0 w0 ω` includes the Kähler conditions
on both forms and equality of their real cohomology classes. -/
theorem autZeroPreservesKahlerClass [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (w0 om : Forms n Y) (hom : H0 w0 om)
    (f : Diffeos (mabuchiManifold n Y))
    (hf : f ∈ autZero (mabuchiManifold n Y)) :
    H0 w0 (pull (biholOfAutZero n Y f hf) om) := by
  exact pull_in_class (biholOfAutZero n Y f hf)
    (autZero_compactOpen n Y f hf) hom

end ComplexFiberBundle.Geometry.Mabuchi

end
