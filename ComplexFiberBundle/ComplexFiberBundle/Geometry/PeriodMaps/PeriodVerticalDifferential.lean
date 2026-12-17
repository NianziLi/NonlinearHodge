import ComplexFiberBundle.Geometry.PeriodMaps.PolarizedPeriodCharts

noncomputable section
open Set Filter
open scoped Topology
namespace NzLean.VariationNonabelianHodgeStructure.PeriodCharts

set_option maxHeartbeats 2400000

variable {S : Type*} {k : ℕ}

/-- Integral translations preserve the base point. -/
def orbitBase (A : S → HodgeFiber k) : OrbitSpace A → S :=
  Quotient.lift Point.base (by
    rintro a b ⟨m,rfl⟩
    rfl)

theorem orbitBase_map (A : S → HodgeFiber k) (x : Point S k) :
    orbitBase A (orbitMap A x) = x.base := rfl

namespace Frame
variable {E : Type*} [TopologicalSpace S] [TopologicalSpace (Point S k)]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {A : S → HodgeFiber k} (c : Frame E A)
  {e f : OpenPartialHomeomorph (OrbitSpace A) (E × D k)}

theorem coord_base {z : E × D k} (hz : z ∈ c.coord.target) :
    (c.coord.symm z).base = c.base.symm z.1 := by
  have h := (c.source_iff _).mp (c.coord.map_target hz)
  have he := c.coord_eq _ h
  rw [c.coord.right_inv hz] at he
  have he' : z.1 = c.base (c.coord.symm z).base := congrArg Prod.fst he
  exact (c.base.left_inv h).symm.trans (congrArg c.base.symm he'.symm)

theorem base_of_target (he : c.IsPeriodChart e) {z : E × D k} (hz : z ∈ e.target) :
    orbitBase A (e.symm z) = c.base.symm z.1 := by
  rw [he.2 z hz,orbitBase_map]
  exact c.coord_base (he.1 hz)

theorem base_of_source (he : c.IsPeriodChart e) {y : OrbitSpace A} (hy : y ∈ e.source) :
    orbitBase A y ∈ c.base.source := by
  have hz := e.map_source hy
  have h := c.base_of_target he hz
  rw [e.left_inv hy] at h
  rw [h]
  exact c.base.map_target ((c.target_iff _).mp (he.1 hz))

theorem base_eq (he : c.IsPeriodChart e) {y : OrbitSpace A} (hy : y ∈ e.source) :
    (e y).1 = c.base (orbitBase A y) := by
  have hz := e.map_source hy
  have h := c.base_of_target he hz
  rw [e.left_inv hy] at h
  rw [h,c.base.right_inv ((c.target_iff _).mp (he.1 hz))]

/-- The lift in the second chart, expressed in the first vector frame,
converts to the second component by the linear change of frame. -/
theorem vertical_value (d : Frame E A) (he : c.IsPeriodChart e)
    (hf : d.IsPeriodChart f) {z : E × D k}
    (hz : z ∈ e.target) (hfz : e.symm z ∈ f.source) :
    let s := orbitBase A (e.symm z)
    (f (e.symm z)).2 =
      ((c.bb s).symm.trans (d.bb s)) (c.coord (d.coord.symm (f (e.symm z)))).2 := by
  let y := f (e.symm z)
  let p := d.coord.symm y
  have hy : y ∈ f.target := f.map_source hfz
  have hp : e.symm z = orbitMap A p := (f.left_inv hfz).symm.trans (hf.2 _ hy)
  have hb : orbitBase A (e.symm z) = p.base := congrArg (orbitBase A) hp
  have hs : p.base ∈ c.base.source := hb ▸ c.base_of_source he (e.map_target hz)
  have ht : p.base ∈ d.base.source := hb ▸ d.base_of_source hf hfz
  have hdy : y = (d.base p.base, d.bb p.base p.val) :=
    (d.coord.right_inv (hf.1 hy)).symm.trans (d.coord_eq p ht)
  change y.2 = d.bb (orbitBase A (e.symm z)) ((c.bb (orbitBase A (e.symm z))).symm
    (c.coord p).2)
  rw [hb,c.coord_eq p hs,hdy]
  simp

/-- At a fixed base point, the relative differential of the quotient
transition is exactly the transition of the vector bundle. -/
theorem vertical_change (d : Frame E A) (he : c.IsPeriodChart e)
    (hf : d.IsPeriodChart f) {z : E × D k}
    (hz : z ∈ e.target) (hfz : e.symm z ∈ f.source) (hc : c.LiftChange d e f z) :
    let s := orbitBase A (e.symm z)
    HasFDerivAt (fun v : D k => (f (e.symm (z.1,v))).2)
      (((c.bb s).symm.trans (d.bb s)).toContinuousLinearMap) z.2 := by
  let s := orbitBase A (e.symm z)
  let T := ((c.bb s).symm.trans (d.bb s)).toContinuousLinearMap
  let L := fun v : D k => (c.coord (d.coord.symm (f (e.symm (z.1,v))))).2
  have hd : HasFDerivAt (T ∘ L) T z.2 := by
    simpa only [ContinuousLinearMap.comp_id] using T.hasFDerivAt.comp z.2 hc.2.2
  apply hd.congr_of_eventuallyEq
  have hinc : Continuous (fun v : D k => (z.1,v)) := continuous_const.prodMk continuous_id
  have hlim : Tendsto (fun v : D k => (z.1,v)) (𝓝 z.2) (𝓝 z) := hinc.continuousAt
  have hx := (e.symm.continuousAt hz).eventually_mem (f.open_source.mem_nhds hfz)
  filter_upwards [hlim.eventually (e.open_target.mem_nhds hz),hlim.eventually hx]
    with v he' hf'
  have hb : orbitBase A (e.symm (z.1,v)) = s :=
    (c.base_of_target he he').trans (c.base_of_target he hz).symm
  have hval := c.vertical_value d he hf he' hf'
  dsimp only at hval
  rw [hb] at hval
  exact hval

end Frame
end NzLean.VariationNonabelianHodgeStructure.PeriodCharts
end
