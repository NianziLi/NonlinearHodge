import ComplexFiberBundle.Geometry.HodgeVariation.GraphRealization
import ComplexFiberBundle.Geometry.HodgeVariation.GraphSingularCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.GraphPeriodHorizontal

/-! Horizontal de Rham coordinates obtained from actual rank-one connections. -/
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

open TConnection ZeroHiggs
open ComplexFiberBundle.Geometry.PeriodMaps
namespace LocalGraph
variable (m : LocalGraph hf family k) (r : S) (hr : r ∈ m.dom)
    {W : Opens S} (s : W) (hs : s.val ∈ m.dom)


variable [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
    (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

def Punctured (t : ℂ) (z : Two k) : Prop :=
  ∃ (U : Opens S) (hu : s.val ∈ U) (_ : U ≤ W)
      (a : Logarithms hf U) (α : LocalForms hf a) (c : BasicCocycle hf U),
    LineConnection hf (fun _ => t) (expTransitions D a) α ∧
    Nonempty (Resolves hf (fun _ => t) a α c) ∧
    (m.lineVector ⟨s.val,hu⟩ hs surj dim a =ᶠ[𝓝 s.val] fun _ => z.1) ∧
    (∀ᶠ y in 𝓝 s.val, ∃ (hy : y ∈ U) (h : y ∈ m.dom)
      (L : FlatPeriods.AbsoluteLine (CurveFiber f y)),
      FiberTransitions hf (fun _ => t) c ⟨y,hy⟩ L ∧
      t⁻¹ • m.flatVector ⟨s.val,hu⟩ hs c y = logFlat (m.π y) t z ∧
      FlatPeriods.monodromy (FlatPeriods.line (FlatPeriods.transport L)) =
        FlatPeriods.exponential (m.singular y h (logFlat (m.π y) t z))) ∧
    (∀ B : FlatPeriods.HolomorphicComparison.{0,0,0} f,
      ∃ L : FlatPeriods.AbsoluteLine (CurveFiber f s.val),
        FiberTransitions hf (fun _ => t) c ⟨s.val,hu⟩ L ∧
        FlatPeriods.flatClass L = B.C.atlas B.localContractions s.val
          (FlatPeriods.reduce (m.singular s.val hs (logFlat (m.π s.val) t z))))

theorem punctured (t : ℂ) (ht : t ≠ 0) (z : Two k) :
    m.Punctured s hs surj dim t z := by
  obtain ⟨U,hu,j,a,α,c,hα,hc,hv,hb⟩ := m.actual s hs surj dim t z
  let x : U := ⟨s.val,hu⟩
  have log : ∀ᶠ y in 𝓝 s.val,
      t⁻¹ • m.flatCoord x hs (TConnection.flatClass hf family c) y =
        logFlat (m.π y) t z := by
    filter_upwards [hv] with y hy
    rw [logFlat_numer _ ht,← hy]
    rfl
  refine ⟨U,hu,j,a,α,c,hα,hc,hb,?_,?_⟩
  · filter_upwards [log,m.holonomy_near x hs t c] with y he h
    obtain ⟨hy,h',L,hL,e⟩ := h
    exact ⟨hy,h',L,hL,he,by rw [← he];exact e⟩
  · intro B
    obtain ⟨L,hL,e⟩ := m.flat_class x hs (fun _ => t) c B
    exact ⟨L,hL,by rw [← log.self_of_nhds];exact e⟩

def chartPeriod : E → MarkedPeriodMatrix k := m.π ∘ (chartAt E r).symm

omit [T2Space X] [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X] in
include hr in
theorem chart_hol : DifferentiableAt ℂ (m.chartPeriod r) (center E r) :=
  (in_chart (m.dom.isOpen.eventually_mem hr |>.mono (fun y hy => m.hol y hy))).self_of_nhds

omit [T2Space X] [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem chart_eq : m.chartPeriod r (center E r) = m.π r := by
  exact congrArg m.π ((chartAt E r).left_inv (mem_chart_source E r))

/-- With the de Rham chart identified on a neighborhood, its derivative
along t ξ fixes the vertical correction uniquely, on the entire parameter
line. -/
def ResidualAt (z : Two k) : Prop :=
  (∀ t : ℂ, t ≠ 0 → m.Punctured s hs surj dim t z) ∧
    ∀ ξ : E, ∃! Y : ℂ → Two k, (∀ t, DifferentiableAt ℂ Y t) ∧
      (∀ t : ℂ, t ≠ 0 → horizontal (m.chartPeriod s.val) (center E s.val) ξ z t (Y t)) ∧
      (0,Y 0) = periodCotangentTheta (m.chartPeriod s.val) (center E s.val,z) ξ

theorem residual_at (z : Two k) : m.ResidualAt s hs surj dim z := by
  refine ⟨fun t ht => m.punctured s hs surj dim t ht z,?_⟩
  intro ξ
  have h := m.chart_hol s.val hs
  exact ⟨fun _ => residue (m.chartPeriod s.val) (center E s.val) ξ z,
    ⟨fun _ => differentiableAt_const _,
      fun _ ht => (CurveRank.horizontal_iff _ _ _ h _ ht _).mpr rfl,residue_eq _ _ _ _⟩,
    fun Y hY => CurveRank.unique_lift _ _ _ h z Y (hY.1 0).continuousAt hY.2.1⟩
end LocalGraph

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.Curve
end
