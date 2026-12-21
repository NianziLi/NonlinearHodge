import NonlinearBKNMorphism.Geometry.Correspondence.ProductTransition
import NonlinearBKNMorphism.Geometry.Correspondence.AtlasTransfer

/-!
# Full overlap data from ordinary product charts

The fiber change constructed from the two trivializations has the
required measure transformation. The projected source vectors change
by the base tangent map. Thus the same seven product-chart fields
determine the source blocks and all the transitions used to construct
the global balanced metric.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.ProductCharts
open MeasureTheory
open scoped Manifold Topology

variable {B V S F X : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    [TopologicalSpace F] [MeasurableSpace F] [ChartedSpace V F]
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (B × V) X]
    {μ : Measure X} {ν : Measure (B × V)} {σ : Measure S} {τ : Measure B}
    {δ : Measure F} {dV : Measure V} {n : ℕ} {T : VolumeAtlas μ ν}
    {g : Balanced T n} {A : VolumeAtlas σ τ} {C : VolumeAtlas δ dV}
    {π : X → S}


variable (P : ProductCharts T A C π) [CompactSpace F] [T2Space X]

theorem weight_pos (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source) (y : F) :
    0 < (P.weight i j s hi hj y : ℝ) :=
  div_pos (P.relative_pos i s hi y)
    (mul_pos (A.baseAbsDet_pos _) (P.relative_pos j s hj _))

variable (g : Balanced T n) (frame : g.FrameChange)

include frame in
theorem frame_fst (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source)
    (a d : Fin C.count) (y : F) (ha : y ∈ (C.patch a).chart.source)
    (hd : P.change i j s hi hj y ∈ (C.patch d).chart.source) (r : Fin n) :
    let x := (P.atPoint i s hi y).val
    let t := A.baseChange i j s hi hj
    t (g.v (P.patch i a) x r).1 = (g.v (P.patch j d) x r).1 ∧
    t (g.w (P.patch i a) x r).1 = (g.w (P.patch j d) x r).1 := by
  intro x t
  have hp := P.point_inside i s hi a y ha
  have hq := P.change_inside i j s hi hj d y hd
  have h := frame _ _ x hp hq r
  have tr := P.change_fst i j s hi hj a d y _ ha hd (P.same i j s hi hj y) hq
  exact ⟨(tr _).symm.trans (congrArg Prod.fst h.1), (tr _).symm.trans (congrArg Prod.fst h.2)⟩

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [BorelSpace V] [dV.IsAddHaarMeasure]
    [T2Space F] [SecondCountableTopology F] [BorelSpace F]
    (tj : T.JacobianLaw) (cj : C.JacobianLaw)
    (tr : ∀ p, ContinuousOn (T.patch p).jac (T.patch p).chart.source)
    (cr : ∀ a, ContinuousOn (C.patch a).jac (C.patch a).chart.source)

include tj cj tr cr in
theorem measure_change (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source) :
    MeasurePreserving (P.change i j s hi hj).toMeasurableEquiv
      (δ.withDensity fun y => P.weight i j s hi hj y) δ :=
  C.measurePreserving_of_chart_jacobian cr cj (P.change i j s hi hj)
    (P.weight i j s hi hj) (P.weight_continuous tj cj tr cr i j s hi hj)
    (P.weight_pos i j s hi hj)
    (fun a d y ha hd => (P.change_vertical i j s hi hj a d y ha hd).differentiableAt)
    (P.weight_jacobian tj cj i j s hi hj)

/-- The complete overlap data for the pushed bivector density. -/
def transitions (tr : ∀ p, ContinuousOn (T.patch p).jac (T.patch p).chart.source)
    (cr : ∀ a, ContinuousOn (C.patch a).jac (C.patch a).chart.source) :
    (P.toFiberBlocks g frame tj cj).Transitions := by
  intro i j s hi hj
  exact {
    e := (P.change i j s hi hj).toMeasurableEquiv
    same := P.same i j s hi hj
    weight := P.weight i j s hi hj
    measurable := (P.weight_continuous tj cj tr cr i j s hi hj).measurable
    volume := P.measure_change tj cj tr cr i j s hi hj
    product := P.weight_product tj cj i j s hi hj
    frame := P.frame_fst g frame i j s hi hj }

end NonlinearBKNMorphism.Bochner.ProductCharts
