import ComplexFiberBundle.Geometry.PeriodMaps.PeriodTotalSpaceCharts

noncomputable section
open Set Filter
open scoped Topology
namespace NzLean.VariationNonabelianHodgeStructure.PeriodCharts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

section PullAtlas
variable {Y M J G : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
  (A : HAtlas Y M J) (e : G ≃ Y)

/-- The quotient chart obtained by composing a sheet inverse with the
orbit map. The equation on inverse charts below identifies this atlas
as the one coming from the direct sum. -/
def transportAtlas : HAtlas G M J where
  chart i := e.toPartialEquiv.trans (A.chart i)
  cover x := by
    obtain ⟨i,hi⟩ := A.cover (e x)
    exact ⟨i,trivial,hi⟩
  overlap i j := by
    rw [show (((e.toPartialEquiv.trans (A.chart i)).symm.trans
      (e.toPartialEquiv.trans (A.chart j))).source) =
      ((A.chart i).symm.trans (A.chart j)).source by
      ext z
      change ((z ∈ (A.chart i).target ∧ True) ∧
        True ∧ e (e.symm ((A.chart i).symm z)) ∈ (A.chart j).source) ↔
        z ∈ (A.chart i).target ∧ (A.chart i).symm z ∈ (A.chart j).source
      simp]
    exact A.overlap i j
  hol := by
    intro i j z hz hj
    have h' : e (e.symm ((A.chart i).symm z)) ∈ (A.chart j).source := hj.2
    rw [e.apply_symm_apply] at h'
    change DifferentiableAt ℂ (fun w => A.chart j (e (e.symm ((A.chart i).symm w)))) z
    simp only [e.apply_symm_apply]
    exact A.hol i j z hz.1 h'

theorem transport_hol : (transportAtlas A e).Hol A e := by
  intro i j z hz hj
  change e (e.symm ((A.chart i).symm z)) ∈ (A.chart j).source at hj
  rw [e.apply_symm_apply] at hj
  change (∀ᶠ w in 𝓝 z, e (e.symm ((A.chart i).symm w)) ∈ (A.chart j).source) ∧
    DifferentiableAt ℂ (fun w => A.chart j (e (e.symm ((A.chart i).symm w)))) z
  simp only [e.apply_symm_apply]
  exact ⟨((A.overlap i j).eventually_mem ⟨hz.1,hj⟩).mono (fun _ h => h.2),
    A.hol i j z hz.1 hj⟩

theorem transport_symm_hol : A.Hol (transportAtlas A e) e.symm := by
  intro i j z hz hj
  have h' : e (e.symm ((A.chart i).symm z)) ∈ (A.chart j).source := hj.2
  rw [e.apply_symm_apply] at h'
  constructor
  · filter_upwards [(A.overlap i j).eventually_mem ⟨hz,h'⟩] with w hw
    refine ⟨trivial,?_⟩
    change e (e.symm ((A.chart i).symm w)) ∈ (A.chart j).source
    rw [e.apply_symm_apply]
    exact hw.2
  · change DifferentiableAt ℂ (fun w => A.chart j (e (e.symm ((A.chart i).symm w)))) z
    simp only [e.apply_symm_apply]
    exact A.hol i j z hz h'

end PullAtlas

section Matched
variable {Y Z M J K : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
  (A : HAtlas Y M J) (B : HAtlas Z M K) (f : Y → Z)

/-- Every lift is contained in a coordinate patch on which the map is
literally the identity in the two coordinate systems. -/
def Matched : Prop :=
  ∀ y, ∃ i j, y ∈ (A.chart i).source ∧ A.chart i y ∈ (B.chart j).target ∧
    ∀ z ∈ (B.chart j).target, f ((A.chart i).symm z) = (B.chart j).symm z

theorem matched_hol (h : Matched A B f) : A.Hol B f := by
  apply A.hol_of_local B f
  intro y
  obtain ⟨i,j,hi,hj,hc⟩ := h y
  have he := hc _ hj
  rw [(A.chart i).left_inv hi] at he
  refine ⟨i,j,hi,he.symm ▸ (B.chart j).map_target hj,?_,?_⟩
  · filter_upwards [(B.target_open j).eventually_mem hj] with z hz
    rw [hc z hz]
    exact (B.chart j).map_target hz
  · apply (differentiableAt_id (𝕜 := ℂ)).congr_of_eventuallyEq
    filter_upwards [(B.target_open j).eventually_mem hj] with z hz
    rw [hc z hz,(B.chart j).right_inv hz]
    rfl


theorem matched_local (h : Matched A B f) :
    @IsLocalHomeomorph Y Z A.topology B.topology f := by
  let _ := A.topology
  let _ := B.topology
  apply IsLocalHomeomorph.mk
  intro y
  obtain ⟨i,j,hi,hj,hc⟩ := h y
  refine ⟨(A.op i).trans (B.op j).symm,⟨hi,hj⟩,?_⟩
  intro x hx
  have he := hc (A.chart i x) hx.2
  rw [(A.chart i).left_inv hx.1] at he
  exact he

end Matched

variable {S E I : Type*} {k : ℕ} [TopologicalSpace S] [TopologicalSpace (Point S k)]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Variation S E I k)

namespace Variation

/-- Quotient map on F ⊕ B. Only the B coordinate changes. -/
def sumProjection (x : LPoint (Point S k) (D k)) :
    LPoint (OrbitSpace V.fiber) (D k) := ⟨orbitMap V.fiber x.base,x.val⟩

theorem sumProjection_surjective : Function.Surjective V.sumProjection := by
  rintro ⟨y,v⟩
  obtain ⟨x,rfl⟩ := orbit_onto V.fiber y
  exact ⟨⟨x,v⟩,rfl⟩

theorem sumProjection_eq (x y : LPoint (Point S k) (D k)) :
    V.sumProjection x = V.sumProjection y ↔
      ∃ m : ZVec k, y = ⟨shift V.fiber m x.base,x.val⟩ := by
  cases x
  cases y
  simp only [sumProjection,LPoint.mk.injEq,orbit_eq]
  constructor
  · rintro ⟨⟨m,h⟩,e⟩
    exact ⟨m,h,e.symm⟩
  · rintro ⟨m,h,e⟩
    exact ⟨⟨m,h⟩,e.symm⟩

theorem sum_matched : Matched V.sumAtlas V.productAtlas V.sumProjection := by
  intro y
  obtain ⟨i,hi⟩ := V.cover y.base.base
  have hy := ((V.ch i).source_iff _).mpr hi
  obtain ⟨e,he,ho,heq,_⟩ := V.chart_at_lift i y.base hy
  refine ⟨i,⟨i,e,he⟩,hy,?_,?_⟩
  · change (V.ch i).coord y.base ∈ e.target
    rw [← heq]
    exact e.map_source ho
  · intro z hz
    change z.1 ∈ e.target at hz
    change LPoint.mk (orbitMap V.fiber ((V.ch i).coord.symm z.1))
      (((V.ch i).ff ((V.ch i).coord.symm z.1).base).symm z.2) =
      LPoint.mk (e.symm z.1)
        (((V.ch i).ff (orbitBase V.fiber (e.symm z.1))).symm z.2)
    rw [he.2 z.1 hz]
    rfl

abbrev SumOrbit := Quotient (Setoid.ker V.sumProjection)

def sumOrbit (x : LPoint (Point S k) (D k)) : V.SumOrbit :=
  Quotient.mk (Setoid.ker V.sumProjection) x

theorem sumOrbit_eq (x y : LPoint (Point S k) (D k)) :
    V.sumOrbit x = V.sumOrbit y ↔
      ∃ m : ZVec k, y = ⟨shift V.fiber m x.base,x.val⟩ :=
  (show V.sumOrbit x = V.sumOrbit y ↔ V.sumProjection x = V.sumProjection y from
    ⟨Quotient.exact,fun h => by apply Quotient.sound; exact h⟩).trans (V.sumProjection_eq x y)

theorem sum_local :
    @IsLocalHomeomorph _ _ V.sumAtlas.topology V.productAtlas.topology V.sumProjection :=
  matched_local _ _ _ V.sum_matched

theorem sum_quotient :
    @Topology.IsQuotientMap _ _ V.sumAtlas.topology V.productAtlas.topology V.sumProjection := by
  let _ := V.sumAtlas.topology
  let _ := V.productAtlas.topology
  exact V.sum_local.isOpenMap.isQuotientMap V.sum_local.continuous V.sumProjection_surjective

abbrev orbitSumTopology : TopologicalSpace V.SumOrbit :=
  let _ := V.sumAtlas.topology
  inferInstance

/-- Quotient topology on the left and the pullback bundle topology on
the right, with no global flat marking. -/
def productHomeo :
    @Homeomorph V.SumOrbit (LPoint (OrbitSpace V.fiber) (D k))
      V.orbitSumTopology V.productAtlas.topology := by
  let _ := V.sumAtlas.topology
  let _ := V.productAtlas.topology
  let f : C(LPoint (Point S k) (D k),LPoint (OrbitSpace V.fiber) (D k)) :=
    ⟨V.sumProjection,V.sum_local.continuous⟩
  exact Topology.IsQuotientMap.homeomorph (f := f) V.sum_quotient

def productEquiv : V.SumOrbit ≃ LPoint (OrbitSpace V.fiber) (D k) := by
  let _ := V.orbitSumTopology
  let _ := V.productAtlas.topology
  exact V.productHomeo.toEquiv

theorem productEquiv_apply (x : LPoint (Point S k) (D k)) :
    V.productEquiv (V.sumOrbit x) = V.sumProjection x := rfl

def quotientAtlas := transportAtlas V.productAtlas V.productEquiv

theorem product_bihol :
    V.quotientAtlas.Hol V.productAtlas V.productEquiv ∧
    V.productAtlas.Hol V.quotientAtlas V.productEquiv.symm :=
  ⟨transport_hol _ _, transport_symm_hol _ _⟩

theorem quotientAtlas_topology : V.quotientAtlas.topology = V.orbitSumTopology := by
  let _ := V.productAtlas.topology
  apply TopologicalSpace.ext
  funext U
  apply propext
  have h₁ : @Continuous V.SumOrbit _ V.quotientAtlas.topology V.productAtlas.topology
      V.productEquiv := V.product_bihol.1.continuous
  have h₂ : @Continuous _ V.SumOrbit V.productAtlas.topology V.quotientAtlas.topology
      V.productEquiv.symm := V.product_bihol.2.continuous
  have h₃ : @Continuous V.SumOrbit _ V.orbitSumTopology V.productAtlas.topology
      V.productEquiv := by
    let _ := V.orbitSumTopology
    exact V.productHomeo.continuous
  have h₄ : @Continuous _ V.SumOrbit V.productAtlas.topology V.orbitSumTopology
      V.productEquiv.symm := by
    let _ := V.orbitSumTopology
    exact V.productHomeo.symm.continuous
  constructor
  · intro hu
    have he := continuous_def.mp h₃ _ (continuous_def.mp h₂ _ hu)
    simpa only [← preimage_comp,Equiv.symm_comp_self,preimage_id] using he
  · intro hu
    have he := continuous_def.mp h₁ _ (continuous_def.mp h₄ _ hu)
    simpa only [← preimage_comp,Equiv.symm_comp_self,preimage_id] using he

/-- Every quotient chart is the projection of a genuine direct-sum chart,
including all values of the F coordinate. -/
theorem quotient_inverse (i : Sheet V) (z : (E × D k) × D k)
    (hz : z ∈ (V.quotientAtlas.chart i).target) :
    z ∈ (V.sumAtlas.chart i.id).target ∧
      (V.quotientAtlas.chart i).symm z = V.sumOrbit ((V.sumAtlas.chart i.id).symm z) := by
  have he : z.1 ∈ i.e.target := hz.1
  refine ⟨i.chart.1 he,?_⟩
  apply V.productEquiv.injective
  change V.productEquiv (V.productEquiv.symm ((V.productAtlas.chart i).symm z)) =
    V.productEquiv (V.sumOrbit ((V.sumAtlas.chart i.id).symm z))
  rw [Equiv.apply_symm_apply,productEquiv_apply]
  change LPoint.mk (i.e.symm z.1)
    (((V.ch i.id).ff (orbitBase V.fiber (i.e.symm z.1))).symm z.2) =
    LPoint.mk (orbitMap V.fiber ((V.ch i.id).coord.symm z.1))
      (((V.ch i.id).ff ((V.ch i.id).coord.symm z.1).base).symm z.2)
  rw [i.chart.2 z.1 he]
  rfl

end Variation

end NzLean.VariationNonabelianHodgeStructure.PeriodCharts
end
