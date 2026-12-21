import NonlinearBKNMorphism.Geometry.HiggsBundles.HiggsCoverDescent
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Maps.Proper.Basic

/-! # The complex structure pulled back along a local homeomorphism -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.Suspension

universe u
variable {E : Type u} [TopologicalSpace E] {S : ComplexManifold.{u}}
variable {q : E → S.carrier} (cover : IsLocalHomeomorph q)
local notation "J" => 𝓘(ℂ,S.model)

private def coverChart (x : E) : OpenPartialHomeomorph E S.carrier := (cover x).choose

private theorem coverChart_mem (x : E) : x ∈ (coverChart cover x).source :=
  (cover x).choose_spec.1

private theorem coverChart_eq (x : E) : (coverChart cover x : E → S.carrier) = q :=
  (cover x).choose_spec.2.symm

private def coverChartedSpace : ChartedSpace S.carrier E where
  atlas := range (coverChart cover)
  chartAt := coverChart cover
  mem_chart_source := coverChart_mem cover
  chart_mem_atlas x := ⟨x,rfl⟩

/-- Charts on the source are pullbacks of the charts on the target by
the sheets of the local homeomorphism. -/
def liftedChartedSpace : ChartedSpace S.model E :=
  letI := coverChartedSpace (S := S) cover
  ChartedSpace.comp S.model S.carrier E

private def holomorphicChanges (S : ComplexManifold.{u}) : Pregroupoid S.carrier where
  property f s := ContMDiffOn 𝓘(ℂ,S.model) 𝓘(ℂ,S.model) ⊤ f s
  comp hf hg _ _ _ := hg.comp (hf.mono inter_subset_left) (fun _ h => h.2)
  id_mem := contMDiff_id.contMDiffOn
  locality _ h := contMDiffOn_of_locally_contMDiffOn h
  congr _ e hf := hf.congr e

private theorem holomorphic_transition (x y : E) :
    ContMDiffOn J J ⊤ ((coverChart cover x).symm.trans (coverChart cover y))
      ((coverChart cover x).symm.trans (coverChart cover y)).source := by
  intro s hs
  apply contMDiffWithinAt_id.congr
  · intro t ht
    change coverChart cover y ((coverChart cover x).symm t) = t
    exact (congrFun (coverChart_eq cover y) _).trans
      ((congrFun (coverChart_eq cover x) _).symm.trans ((coverChart cover x).right_inv ht.1))
  · change coverChart cover y ((coverChart cover x).symm s) = s
    exact (congrFun (coverChart_eq cover y) _).trans
      ((congrFun (coverChart_eq cover x) _).symm.trans ((coverChart cover x).right_inv hs.1))

theorem liftedIsManifold :
    letI := liftedChartedSpace (S := S) cover
    IsManifold J ⊤ E := by
  letI := coverChartedSpace (S := S) cover
  let G := (holomorphicChanges S).groupoid
  letI : @HasGroupoid S.carrier _ E _ (coverChartedSpace (S := S) cover) G := by
    constructor
    intro e e' he he'
    change e ∈ range (coverChart (S := S) cover) at he
    change e' ∈ range (coverChart (S := S) cover) at he'
    obtain ⟨x,rfl⟩ := he
    obtain ⟨y,rfl⟩ := he'
    exact ⟨holomorphic_transition cover x y, holomorphic_transition cover y x⟩
  letI : ChartedSpace S.model E := ChartedSpace.comp S.model S.carrier E
  refine { StructureGroupoid.HasGroupoid.comp (G₁ := contDiffGroupoid ⊤ J) (H₃ := E) G ?_ with }
  intro e he
  rw [isLocalStructomorphOn_contDiffGroupoid_iff]
  exact he

private theorem cover_contMDiff :
    letI := liftedChartedSpace (S := S) cover
    ContMDiff J J ⊤ q := by
  letI := coverChartedSpace (S := S) cover
  letI : ChartedSpace S.model E := ChartedSpace.comp S.model S.carrier E
  intro x
  have h : ContMDiffAt J J ⊤ (coverChart cover x) x := by
    apply contMDiffAt_iff.mpr
    refine ⟨(coverChart cover x).continuousAt (coverChart_mem cover x),?_⟩
    apply contDiffWithinAt_id.congr_of_eventuallyEq_of_mem
    · filter_upwards [extChartAt_target_mem_nhdsWithin (I := J) x] with y hy
      exact writtenInExtChartAt_chartAt_comp (I := J) x hy
    · exact ⟨_,rfl⟩
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun (coverChart_eq cover x).symm))

private theorem cover_inverse_contMDiffOn (x : E) :
    letI := liftedChartedSpace (S := S) cover
    ContMDiffOn J J ⊤ (coverChart cover x).symm (coverChart cover x).target := by
  letI := coverChartedSpace (S := S) cover
  letI : ChartedSpace S.model E := ChartedSpace.comp S.model S.carrier E
  let e := coverChart cover x
  intro y hy
  let w := e.symm y
  have hw : e w = y := e.right_inv hy
  have hqw : q w = y := (congrFun (coverChart_eq cover x) w).symm.trans hw
  let d := coverChart cover w
  have hd : d w = y := (congrFun (coverChart_eq cover w) w).trans hqw
  have hyChart : y ∈ (chartAt S.model y).source := mem_chart_source _ _
  have cy : ContinuousAt (chartAt S.model y).symm (chartAt S.model y y) :=
    (chartAt S.model y).symm.continuousAt ((chartAt S.model y).map_source hyChart)
  have eNear : ∀ᶠ t in 𝓝[range J] (extChartAt J y y),
      (extChartAt J y).symm t ∈ e.target := by
    apply nhdsWithin_le_nhds
    change ∀ᶠ t in 𝓝 (chartAt S.model y y), (chartAt S.model y).symm t ∈ e.target
    apply cy.eventually_mem
    rw [(chartAt S.model y).left_inv hyChart]
    exact e.open_target.mem_nhds hy
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_iff.mpr
  refine ⟨e.symm.continuousAt hy,?_⟩
  have idAt (t : S.model) (ht : t ∈ (extChartAt J y).target)
      (he : (extChartAt J y).symm t ∈ e.target) :
      writtenInExtChartAt J J y e.symm t = t := by
    have step : d (e.symm ((extChartAt J y).symm t)) = (extChartAt J y).symm t := by
      rw [show (d : E → S.carrier) = q from coverChart_eq cover w,
        ← coverChart_eq cover x]
      exact e.right_inv he
    change extChartAt J w (e.symm ((extChartAt J y).symm t)) = t
    rw [extChartAt_comp]
    change extChartAt J (d w) (d (e.symm ((extChartAt J y).symm t))) = t
    rw [hd,step]
    exact (extChartAt J y).right_inv ht
  apply contDiffWithinAt_id.congr_of_eventuallyEq_of_mem
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := J) y,eNear] with t ht he
    exact idAt t ht he
  · exact ⟨_,rfl⟩

/-- The lifted atlas makes every covering sheet a local biholomorphism. -/
theorem liftedLocalDiffeomorph :
    letI := liftedChartedSpace (S := S) cover
    IsLocalDiffeomorph J J ⊤ q := by
  letI := liftedChartedSpace (S := S) cover
  intro x
  let e := coverChart cover x
  have hf : ContMDiffOn J J ⊤ e e.source := by
    rw [show (e : E → S.carrier) = q from coverChart_eq cover x]
    exact (cover_contMDiff cover).contMDiffOn
  let D : PartialDiffeomorph J J E S.carrier ⊤ :=
    { e.toPartialEquiv with
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := hf
      contMDiffOn_invFun := cover_inverse_contMDiffOn cover x }
  exact ⟨D,coverChart_mem cover x,fun _ _ => (congrFun (coverChart_eq cover x) _).symm⟩

/-- The total space of a covering of a Hausdorff space is Hausdorff. -/
theorem covering_t2Space (cov : IsCoveringMap q) : T2Space E := by
  constructor
  intro a b hab
  by_cases h : q a = q b
  · exact cov.isSeparatedMap a b h hab
  · obtain ⟨U,V,hU,hV,ha,hb,d⟩ := t2_separation h
    exact ⟨q ⁻¹' U,q ⁻¹' V,hU.preimage cov.continuous,hV.preimage cov.continuous,
      ha,hb,disjoint_left.mpr fun x hx hy => disjoint_left.mp d hx hy⟩

/-- Countably sheeted covers of second-countable manifolds are
second-countable. -/
theorem covering_secondCountable (cov : IsCoveringMap q)
    (countableFiber : ∀ s : S.carrier, Countable (q ⁻¹' {s})) :
    SecondCountableTopology E := by
  -- The sheet homeomorphism also covers the case of an empty fiber.
  choose U hmem hU _ e _ using fun s => (cov s).2
  obtain ⟨K,hK,hcover⟩ := TopologicalSpace.countable_cover_nhds (fun s => (hU s).mem_nhds (hmem s))
  letI : Countable K := hK.to_subtype
  let V (s : K) := q ⁻¹' U s.val
  letI (s : K) : SecondCountableTopology (V s) := by
    letI : Countable (q ⁻¹' {s.val}) := countableFiber s.val
    letI : DiscreteTopology (q ⁻¹' {s.val}) := (cov s.val).1
    exact (e s.val).isInducing.secondCountableTopology
  apply secondCountableTopology_of_countable_cover (U := V)
    (fun s => (hU s.val).preimage cov.continuous)
  apply eq_univ_of_forall
  intro x
  have h : q x ∈ ⋃ s ∈ K, U s := by rw [hcover]; trivial
  obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp h
  exact mem_iUnion.mpr ⟨⟨s,hs⟩,hx⟩

/-- A finite-sheeted covering is proper, so it preserves compactness
of the base after passing to the cover. -/
theorem finiteCover_proper (cov : IsCoveringMap q)
    (finiteFiber : ∀ s : S.carrier, Finite (q ⁻¹' {s})) : IsProperMap q := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨cov.continuous,?_,fun s => ?_⟩
  swap
  · letI := finiteFiber s
    exact (Set.toFinite (q ⁻¹' {s})).isCompact
  intro F hF
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro s hs
  obtain ⟨V,hsV,hV,_,Φ,Φ_base⟩ := (cov s).2
  let I := q ⁻¹' ({s} : Set S.carrier)
  letI : Finite I := finiteFiber s
  let Us (i : I) : Set V := (fun t : V => (Φ.symm (t,i)).val) ⁻¹' Fᶜ
  have hu (i : I) : IsOpen (Us i) := hF.isOpen_compl.preimage
    (continuous_subtype_val.comp (Φ.symm.continuous.comp (continuous_id.prodMk continuous_const)))
  let U := ⋂ i, Us i
  have hU : IsOpen U := isOpen_iInter_of_finite hu
  let t₀ : V := ⟨s,hsV⟩
  have ht₀ : t₀ ∈ U := by
    apply mem_iInter.mpr
    intro i
    let x := Φ.symm (t₀,i)
    have hp : q x.val = s := by
      have h := congrArg (fun r : V × I => r.1.val) (Φ.apply_symm_apply (t₀,i))
      exact (Φ_base x).symm.trans h
    exact fun hx => hs ⟨x.val,hx,hp⟩
  have H := hV.isOpenEmbedding_subtypeVal.isOpenMap _ hU
  apply mem_of_superset (H.mem_nhds ⟨t₀,ht₀,rfl⟩)
  rintro b ⟨t,ht,rfl⟩ ⟨x,hx,hxe⟩
  let z : q ⁻¹' V := ⟨x,by
    change q x ∈ V
    rw [hxe]
    exact t.property⟩
  let i := (Φ z).2
  have eq : (t,i) = Φ z := Prod.ext (Subtype.ext (hxe.symm.trans (Φ_base z).symm)) rfl
  have hz : Φ.symm (t,i) = z := by rw [eq,Φ.symm_apply_apply]
  have h := mem_iInter.mp ht i
  change (Φ.symm (t,i)).val ∉ F at h
  apply h
  rw [hz]
  exact hx

theorem finiteCover_compactSpace [CompactSpace S.carrier] (cov : IsCoveringMap q)
    (finiteFiber : ∀ s : S.carrier, Finite (q ⁻¹' {s})) : CompactSpace E := by
  constructor
  simpa only [preimage_univ] using (finiteCover_proper cov finiteFiber).isCompact_preimage isCompact_univ

/-- The complex manifold of a covering with countable fibers. -/
def liftedComplexManifold (cov : IsCoveringMap q)
    (countableFiber : ∀ s : S.carrier, Countable (q ⁻¹' {s})) : ComplexManifold.{u} where
  carrier := E
  model := S.model
  charted := liftedChartedSpace (S := S) cov.isLocalHomeomorph
  smoothAtlas := liftedIsManifold (S := S) cov.isLocalHomeomorph
  hausdorff := covering_t2Space cov
  countableBasis := covering_secondCountable cov countableFiber

theorem liftedComplexManifold_localDiffeomorph (cov : IsCoveringMap q)
    (countableFiber : ∀ s : S.carrier, Countable (q ⁻¹' {s})) :
    letI : ChartedSpace S.model E := (liftedComplexManifold cov countableFiber).charted
    IsLocalDiffeomorph J J ⊤ q :=
  liftedLocalDiffeomorph cov.isLocalHomeomorph

end NonlinearHodge.PaperGeometry.Suspension
