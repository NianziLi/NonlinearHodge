import ComplexFiberBundle.Geometry.HodgeVariation.TransportQuotientCharts
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedParameterTransition
import ComplexFiberBundle.Geometry.PeriodMaps.SmoothCurveAtlas

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e) (s : S)


open SmoothModel

namespace RadialCoordinates

variable {A genus L s} (R : RadialCoordinates A genus L s)
    (ss : SemisimpleGroup G) {κ : Type*}
    (c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ)

abbrev originalCharts (t : ↥R.N.domain) :=
  Common.chart (curveCoordinates A) (Common.fiber_nonempty genus) t.val

abbrev localAtlas := familyAtlas R.N (R.bundleAtlas ss) R.φ R.α

abbrev actual := Marked.Total (R.localAtlas ss) R.originalCharts (hodgeGroup L) 1

abbrev actualPlots :=
  Marked.totalPlots (R.localAtlas ss) R.originalCharts (hodgeGroup L) 1 R.M

abbrev projection (z : R.actual ss) : S := z.2.1.val

abbrev actualCenter := {z : R.actual ss // R.projection ss z = s}

/-- The charts on the marked surface vary in the Teichmüller
parameter. On the projective curve family the two atlases form a
single relative atlas, including the mixed overlaps. -/
structure Compatible : Prop where
  marked : let _ := R.top
           OrbitDefect.ProductChart.MarkedCoordinates R.T (centralSurface A genus s) c
  surface : let _ := R.top
            SurfaceCharts (centralSurface A genus s) c
  mixed : RelativeCoordinates (X := fun t : ↥R.N.domain => CurveFiber f t.val)
    R.M (fun t => Sum.elim (R.originalCharts t) (familyCharts R.N c R.φ R.α t))

variable {c}

omit [T2Space G] [ConnectedSpace G] in
theorem Compatible.change (h : R.Compatible c) :
    Marked.Rechart.Change R.M R.originalCharts (familyCharts R.N c R.φ R.α) := by
  let _ := R.top
  have hf : RelativeCoordinates (X := fun t : ↥R.N.domain => CurveFiber f t.val)
      R.M (familyCharts R.N c R.φ R.α) :=
    RelativeCoordinates.pullback h.marked.hol R.classified (fun t => (R.α t).symm)
  refine Marked.Rechart.compatible ?_ hf h.mixed
  exact ⟨fun t => (Common.relative (curveCoordinates A) (Common.fiber_nonempty genus)).1 t.val,
    fun i => h.mixed.2.1 (.inl i),fun i j => h.mixed.2.2.1 (.inl i) (.inl j),
    fun b i j => h.mixed.2.2.2 b (.inl i) (.inl j)⟩

variable {R} (hc : R.Compatible c)

def Compatible.toMarked : R.actual ss ≃ R.dolbeault ss c :=
  (hc.change R).total (R.localAtlas ss) (hodgeGroup L) 1

def Compatible.marking :
    let _ := familyTopology (R.actualPlots ss)
    let _ := familyTopology (R.plots ss c)
    R.actual ss ≃ₜ R.dolbeault ss c :=
  (hc.change R).homeomorph (R.localAtlas ss) (hodgeGroup L) 1

theorem Compatible.test (P : Parameter) (q : P.Pts → R.actual ss) :
    R.actualPlots ss P q ↔ R.plots ss c P (fun t => hc.toMarked ss (q t)) :=
  (hc.change R).total_iff (R.localAtlas ss) (hodgeGroup L) 1 P q

def Compatible.onCenter : R.actualCenter ss ≃ R.center ss c :=
  ChangePlots.fiber (hc.toMarked ss)
    (sourceBase R.N (R.bundleAtlas ss) c (hodgeGroup L) 1 R.φ R.α) s

include hc in
theorem Compatible.components :
    let _ := R.top
    let J := R.bundleAtlas ss
    let K := hodgeGroup L
    let P := fun δ : bundleLabels A genus L s ss => (rep δ).A
    inducedPlots (Saturated (across (ℂ × Coord d) P c K 1 R.T))
      (regularInclusion (ℂ × Coord d) P c K 1) = Marked.totalPlots J c K 1 R.T := by
  let _ := R.top
  let _ : T2Space (CurveFiber f s) :=
    ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.FiberChart.hausdorff (A.localChart s)
  let _ : CompactSpace (CurveFiber f s) :=
    (ComplexFiberBundle.Geometry.PeriodMaps.CompactFamilyCharts.compact_regular A s).1
  exact (principalComponents.{u} (ℂ × Coord d) c (hodgeGroup L) 1 R.T
    ((Fin 2 → ℝ) × Coord d) (CurveFiber f s × G)
    ((LieCharts.ofComplex e L).complexSemisimple ss) hc.surface).2.2.2

end RadialCoordinates

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
