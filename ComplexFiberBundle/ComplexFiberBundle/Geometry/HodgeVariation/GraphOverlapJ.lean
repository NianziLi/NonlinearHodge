import ComplexFiberBundle.Geometry.HodgeVariation.GraphOverlap
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold TensorProduct
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
open LocalSheaf Flat Picard RelativeDifferential
open ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
open NonlinearHodge.PaperGeometry.PeriodCoordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    {hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f} {family : SmoothProjectiveCurves f}
    {k : ℕ}

open ComplexFiberBundle.Geometry.PeriodMaps
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.CechPeriod
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
namespace LocalGraph
variable (m n : LocalGraph hf family k) (s : S) (hs : s ∈ m.dom) (ht : s ∈ n.dom)
local notation "R" => RealBlock k
local notation "C" => Coordinates (Fin k → ℝ)

include hs in
theorem proj_real_injective {x y : R}
    (h : proj (m.π s) (ofReal x) = proj (m.π s) (ofReal y)) : x = y := by
  change realProj (m.π s) x = realProj (m.π s) y at h
  rw [realProj_eq (m.π s) (m.rePart s) (m.imPart s) rfl (m.im_val s hs),
      realProj_eq (m.π s) (m.rePart s) (m.imPart s) rfl (m.im_val s hs)] at h
  apply project_injective (m.rePart s) (m.imPart s)
  apply Prod.ext
  · funext i
    simpa [complexCoordinate] using congrArg Complex.re (congrFun h i)
  · funext i
    simpa [complexCoordinate] using congrArg Complex.im (congrFun h i)

include hs in
theorem mixed_kernel_iff (x y : R) :
    proj (m.π s) (ofReal x + Complex.I • ofReal y) = 0 ↔
      y = Polarized.J (m.rePart s) (m.imPart s) x := by
  have hj : proj (m.π s) (ofReal x + Complex.I • ofReal
      (Polarized.J (m.rePart s) (m.imPart s) x)) = 0 :=
    graph_kernel (m.π s) _ _ rfl (m.im_val s hs) x
  refine ⟨fun h => ?_,fun h => h.symm ▸ hj⟩
  have e (z : R) : proj (m.π s) (ofReal x + Complex.I • ofReal z) =
      proj (m.π s) (ofReal x) + Complex.I • proj (m.π s) (ofReal z) := by
    simp only [proj,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,map_add,map_smul,smul_add]
    abel
  rw [e] at h hj
  exact m.proj_real_injective s hs
    ((smul_right_injective _ Complex.I_ne_zero) (add_left_cancel (h.trans hj.symm)))

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] [ConnectedSpace (CurveFiber f s)]

theorem trans_J (x : R) :
    m.realTrans n s hs ht (Polarized.J (m.rePart s) (m.imPart s) x) =
      Polarized.J (n.rePart s) (n.imPart s) (m.realTrans n s hs ht x) := by
  let y := Polarized.J (m.rePart s) (m.imPart s) x
  let T := m.realTrans n s hs ht
  obtain ⟨u,hu⟩ := m.kernel_value s hs (ofReal x + Complex.I • ofReal y)
    ((m.mixed_kernel_iff s hs x y).mpr rfl)
  have et : n.vector s ht u.val s = ofReal (T x) + Complex.I • ofReal (T y) := by
    apply (n.singular_bijective s ht).1
    unfold T
    rw [n.singular_value,← m.singular_value s hs,hu,map_add,map_smul,map_add,map_smul,
      m.singular_real_trans,m.singular_real_trans]
  apply (n.mixed_kernel_iff s ht (T x) (T y)).mp
  rw [← et,(n.incl_eq s ht u).self_of_nhds]
  simp [proj,incl]

omit [ConnectedSpace (CurveFiber f s)] in
theorem overlap_J [∀ r, ConnectedSpace (CurveFiber f r)] :
    ChangeNear (m.overlap n s hs ht) (m.chartPeriod s) (n.chartPeriod s) (center E s) := by
  filter_upwards [(chart_tendsto E s).eventually (m.dom.isOpen.eventually_mem hs),
    (chart_tendsto E s).eventually (n.dom.isOpen.eventually_mem ht),
    (chart_tendsto E s).eventually (m.realTrans_near n s hs ht)] with z hy hz he
  let y := (chartAt E s).symm z
  refine ⟨m.imPart y,n.imPart y,(m.im_val y hy).symm,(n.im_val y hz).symm,?_⟩
  intro x
  change m.realTrans n s hs ht (Polarized.J (m.rePart y) (m.imPart y) x) =
    Polarized.J (n.rePart y) (n.imPart y) (m.realTrans n s hs ht x)
  rw [← he hy hz]
  exact m.trans_J n y hy hz x
end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
