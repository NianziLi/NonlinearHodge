import ComplexFiberBundle.Geometry.PeriodMaps.RankOneFlatPeriodQuotient
import ComplexFiberBundle.Geometry.PeriodMaps.SmoothProjectiveFamilyCharts

/-! The rank-one period comparison for a family whose genus is specified
fiber by fiber. It is enough to construct product markings separately
at each point, so the base need not be connected. -/
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

noncomputable section
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open scoped Manifold ContDiff Topology unitInterval
open Filter

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]

theorem product_of_curve {f : X → S} (family : SmoothProjectiveCurves f) (s : S) :
    Nonempty (ProductMark f s) := by
  obtain ⟨_,_,b,hb⟩ := CompactFamilyCharts.smoothProjectiveFamilyChart family s
  exact ⟨⟨b.U,b.openSet,b.center,b.chart.symm.toEquiv,b.symm_over,b.over,hb,
    b.chart.symm.continuous,b.chart.continuous⟩⟩

theorem variable_character (f : X → S) (family : SmoothProjectiveCurves f)
    (g : S → ℕ) (genus : ∀ s : S, HasGenus (CurveFiber f s) (g s)) :
    Nonempty (FlatComparison.{0,0,0} f) := by
  classical
  let A (s : S) : FiberData (CurveFiber f s) := Classical.choice (fiber_data family s (genus s))
  let e (s : S) := fiberIso (A s).a (A s).b
  have markedIso (s : S) (D : ProductMark f s) (u : ↥D.U) (p : Q f u.val) :
      D.deRhamCoord u (e u.val p) = e s (D.quotientCoord u p) :=
    fiber_natural (A s).a (A s).b (A u.val).a (A u.val).b (D.homeo u) p
  exact ⟨{
    data := A
    chart := fun s => Classical.choice (product_of_curve family s)
    compare := e
    integerPeriods := fun s => integerPeriod (A s).a
    evaluateInteger := fun _ _ _ => rfl
    simultaneous := fun s => same_coordinates (A s).b
    formula := by
      intro s v z
      unfold e
      rw [fiber_formula]
      rfl
    loopTransport := by
      intro s v p hp L hL
      change value (monodromy (line L) (loop p hp)) = _
      rw [hL]
      unfold e
      rw [fiber_formula]
      rfl
    quotientProduct := fun _ D => D.quotient_bijective
    lineProduct := fun _ D => D.dR_bijective A
    fixedTransition := fun _ _ D B => locally_fixed family D B
    quotientTransition := fun _ _ D B => D.quotient_change B
    lineTransition := fun _ _ D B => D.line_change B A
    translated := fun _ D => D.linear_translate
    markedFormula := markedIso
    biholomorphic := fun s _ _ _ p x => fiber_holomorphic (A s).a (A s).b p x
    horizontalFrames := fun s _ _ _ p x =>
      (frames_iff (A s) _ x).trans (fiber_holomorphic (A s).a (A s).b p x)
    linearDescent := fun s D _ _ u v x hc =>
      quotient_descends (A s).b (fun y => D.linearCoord (u y) (v y)) x hc
    lifting := fun _ _ _ p x v hv => horizontal_lift p x v hv
    flat := by
      intro s D T _ u p x
      have he (y : T) : monodromy (D.deRhamCoord (u y) (e (u y).val (p y))) =
          torusCharacter (D.quotientCoord (u y) (p y)) :=
        (congrArg monodromy (markedIso s D (u y) (p y))).trans (fiber_formula _ _ _)
      constructor
      · intro h
        filter_upwards [h] with y hy
        rw [he,he] at hy
        exact torusCharacter_inj hy
      · intro h
        filter_upwards [h] with y hy
        rw [he,he,hy] }⟩

theorem variable_flat (f : X → S) (family : SmoothProjectiveCurves f)
    (g : S → ℕ) (genus : ∀ s : S, HasGenus (CurveFiber f s) (g s)) :
    Nonempty (HolomorphicComparison.{0,0,0} f) := by
  obtain ⟨C⟩ := variable_character f family g genus
  let l := fun s => (fiberGeometry family s).1
  exact ⟨{
    C := C
    localContractions := l
    realization := fun s => (fiberGeometry family s).2
    total := C.totalAtlas l
    over := fun _ _ => rfl
    canonical := C.atlas_unique l
    loopFormula := C.loop_atlas l
    productFormula := fun _ D => C.flat_product D l
    change := fun _ _ D => C.flat_change D l
    flatTransitions := fun _ _ D => C.constant_change D l
    family := fun _ D _ _ _ u₀ hu B ho P => C.analytic_open D u₀ l P hu B ho
    relativeConnection := fun _ D _ _ _ u₀ B L => D.realizeFamily u₀ L B
    horizontal := fun _ D _ _ _ u₀ hu B ho P => C.horizontal_open D u₀ l P hu B ho
  }⟩

end
end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
