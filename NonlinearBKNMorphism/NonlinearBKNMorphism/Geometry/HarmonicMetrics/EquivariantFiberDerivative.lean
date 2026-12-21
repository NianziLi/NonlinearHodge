import NonlinearBKNMorphism.Geometry.HarmonicMetrics.UnitaryFiberSimpson
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HolomorphicReductionAction

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle NzLean.DifferentialGeometry.Lemma232
open NzLean.NonlinearHarmonicMetrics.Lemma54
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (HolomorphicAction)
open NzLean.Arithmetic.AssociatedTau NzLean.DifferentialGeometry.AssociatedCharts231
open scoped Topology Manifold ContDiff

namespace ComplexFiberBundle.Geometry.HarmonicMetrics

universe u

/-- Along a real curve through the identity, the ordinary derivative in
the preferred fiber coordinates is the negative of the signed field. -/
private theorem orbit_velocity_in_chart (G Y : ComplexManifold.{u})
    [Group G.carrier] [MulAction G.carrier Y.carrier]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    (hy : HolomorphicAction G.model Y.model G.carrier Y.carrier)
    {c : ℝ → G.carrier} {v : G.model} (hc : c 0 = 1) (hct : ContinuousAt c 0)
    (hcv : HasDerivAt (fun t => unitChart G (c t)) v 0) (y : Y.carrier) :
    HasDerivAt (fun t => chartAt Y.model y (c t • y)) (-(actionField G Y v y)) 0 := by
  have ha : HolAction G Y := holomorphic_action_charts G Y hy
  rw [actionField_eq G Y ha,neg_neg]
  have hd : HasFDerivAt (actionAtOne G Y y)
      ((fderiv ℂ (actionAtOne G Y y) (unitCoord G)).restrictScalars ℝ) (unitChart G (c 0)) := by
    rw [hc]
    exact ((orbitSmooth ha y).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  apply (hd.comp_hasDerivAt 0 hcv).congr_of_eventuallyEq
  have hm : c 0 ∈ (unitChart G).source := by rw [hc]; exact mem_chart_source _ _
  filter_upwards [hct.eventually ((unitChart G).open_source.eventually_mem hm)] with t ht
  change chartAt Y.model y (c t • y) =
    chartAt Y.model y ((unitChart G).symm (unitChart G (c t)) • y)
  rw [(unitChart G).left_inv ht]

/-- The derivative of a holomorphic fiber map, written in its preferred
source and target charts, is its complex manifold differential. -/
private theorem fiber_map_chart_derivative {Y Z : ComplexManifold.{u}}
    (ψ : ComplexManifold.HolomorphicMap Y Z) (y : Y.carrier) :
    HasFDerivAt (fun z => chartAt Z.model (ψ y) (ψ ((chartAt Y.model y).symm z)))
      (mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Z.model) ψ y : Y.model →L[ℂ] Z.model)
      (chartAt Y.model y y) := by
  have hd := (ψ.holomorphic y).hasMFDerivAt.2
  change HasFDerivWithinAt
    (fun z => chartAt Z.model (ψ y) (ψ ((chartAt Y.model y).symm z)))
    (mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Z.model) ψ y : Y.model →L[ℂ] Z.model)
    (Set.range (id : Y.model → Y.model)) (chartAt Y.model y y) at hd
  rw [Set.range_id] at hd
  exact hd.hasFDerivAt (Filter.univ_mem)

/-- Equivariance along two curves through the identities intertwines the
associated signed infinitesimal actions via the fiber differential. -/
theorem equivariant_fiber_derivative (G H Y Z : ComplexManifold.{u})
    [Group G.carrier] [Group H.carrier]
    [MulAction G.carrier Y.carrier] [MulAction H.carrier Z.carrier]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedSpace ℝ H.model] [IsScalarTower ℝ ℂ H.model]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [NormedSpace ℝ Z.model] [IsScalarTower ℝ ℂ Z.model]
    (hy : HolomorphicAction G.model Y.model G.carrier Y.carrier)
    (hz : HolomorphicAction H.model Z.model H.carrier Z.carrier)
    (ψ : ComplexManifold.HolomorphicMap Y Z)
    {c : ℝ → G.carrier} {d : ℝ → H.carrier} {v : G.model} {w : H.model}
    (hc : c 0 = 1) (hd : d 0 = 1) (hct : ContinuousAt c 0) (hdt : ContinuousAt d 0)
    (hcv : HasDerivAt (fun t => unitChart G (c t)) v 0)
    (hdw : HasDerivAt (fun t => unitChart H (d t)) w 0)
    (y : Y.carrier) (he : ∀ᶠ t in 𝓝 (0 : ℝ), ψ (c t • y) = d t • ψ y) :
    mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Z.model) ψ y (actionField G Y v y) =
      actionField H Z w (ψ y) := by
  have hu := orbit_velocity_in_chart G Y hy hc hct hcv y
  have ht := orbit_velocity_in_chart H Z hz hd hdt hdw (ψ y)
  let L : Y.model →L[ℂ] Z.model := mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Z.model) ψ y
  let f := fun z => chartAt Z.model (ψ y) (ψ ((chartAt Y.model y).symm z))
  have hf : HasFDerivAt f (L.restrictScalars ℝ) (chartAt Y.model y (c 0 • y)) := by
    rw [hc,one_smul]
    exact (fiber_map_chart_derivative ψ y).restrictScalars ℝ
  have ho : ContinuousAt (fun t => c t • y) 0 :=
    hy.1.continuousAt.comp (f := fun t => (c t,y)) (hct.prodMk_nhds continuousAt_const)
  have hm : c 0 • y ∈ (chartAt Y.model y).source := by
    rw [hc,one_smul]
    exact mem_chart_source _ _
  have eq : f ∘ (fun t => chartAt Y.model y (c t • y)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => chartAt Z.model (ψ y) (d t • ψ y)) := by
    filter_upwards [he,ho.eventually ((chartAt Y.model y).open_source.eventually_mem hm)]
      with t h h'
    simp only [Function.comp_apply,f,(chartAt Y.model y).left_inv h',h]
  have hvel : L (-(actionField G Y v y)) = -(actionField H Z w (ψ y)) :=
    (hf.comp_hasDerivAt 0 hu).unique (ht.congr_of_eventuallyEq eq)
  rw [map_neg,neg_inj] at hvel
  exact hvel

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
