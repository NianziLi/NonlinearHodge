import NonlinearBKNMorphism.Geometry.KahlerFibrations.AssociatedOrbitCharts

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


variable {B E V T S H G P : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup T] [NormedSpace ℂ T]
  [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace H] [ChartedSpace E H]
  [Group G] [TopologicalSpace G] [ChartedSpace V G] [MulAction G H]
  [TopologicalSpace P] [ChartedSpace T P]

local notation "IB" => 𝓘(ℂ,B)
local notation "J" => 𝓘(ℂ,E)
local notation "M" => 𝓘(ℂ,B × E)
local notation "U" => ModelWithCorners.prod 𝓘(ℂ,B) (𝓘(ℂ,E))
local notation "VG" => 𝓘(ℂ,V)
local notation "TP" => 𝓘(ℂ,T)


namespace AssociatedCharts
open TopologicalSpace
variable {π : PrincipalAtlas ℂ B V T S G P} (D : AssociatedCharts π E H)

theorem change_source (i j : S) :
    ((D.product j).symm.trans (D.product i)).source = (D.dom i ∩ D.dom j) ×ˢ univ := by
  ext z
  change (z ∈ D.dom j ×ˢ (univ : Set H) ∧ D.base ((D.product j).symm z) ∈ D.dom i) ↔ _
  constructor
  · rintro ⟨hz,h⟩
    rw [D.product_base _ _ hz.1] at h
    exact ⟨⟨h,hz.1⟩,hz.2⟩
  · intro hz
    exact ⟨⟨hz.1.2,hz.2⟩,by rw [D.product_base _ _ hz.1.2]; exact hz.1.1⟩

def core : ChartedSpaceCore (S × H) D.Total where
  atlas := range D.product
  chartAt p := D.product (D.base p)
  mem_chart_source p := D.cover _
  chart_mem_atlas p := ⟨_,rfl⟩
  open_source := by
    rintro _ _ ⟨j,rfl⟩ ⟨i,rfl⟩
    rw [D.change_source]
    exact ((D.hdom i).inter (D.hdom j)).prod isOpen_univ
  continuousOn_toFun := by
    rintro _ _ ⟨j,rfl⟩ ⟨i,rfl⟩ z hz
    rw [D.change_source] at hz
    exact (D.change_reg i j z hz.1).continuousAt.continuousWithinAt

instance : TopologicalSpace D.Total := D.core.toTopologicalSpace

abbrev prodCharts : ChartedSpace (S × H) D.Total := D.core.toChartedSpace

instance : ChartedSpace (B × E) D.Total :=
  letI := D.prodCharts
  ChartedSpace.comp (ModelProd B E) (S × H) D.Total

theorem smooth_product_center (p : D.Total) :
    ContMDiffAt M U ∞ (D.product (D.base p)) p := by
  let := D.prodCharts
  let : ChartedSpace (ModelProd B E) D.Total := ChartedSpace.comp (ModelProd B E) (S × H) D.Total
  rw [modelWithCornersSelf_prod]
  have hz := mem_chart_source (S × H) p
  apply contMDiffAt_iff.mpr
  refine ⟨(chartAt (S × H) p).continuousAt hz, ?_⟩
  apply contDiffWithinAt_id.congr_of_eventuallyEq_of_mem
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := U) p] with z hz
    exact writtenInExtChartAt_chartAt_comp (I := U) p hz
  · exact ⟨_,rfl⟩

theorem smooth_inverse_center (p : D.Total) :
    ContMDiffAt U M ∞ (D.product (D.base p)).symm (D.product (D.base p) p) := by
  let := D.prodCharts
  let : ChartedSpace (ModelProd B E) D.Total := ChartedSpace.comp (ModelProd B E) (S × H) D.Total
  rw [modelWithCornersSelf_prod]
  let e := chartAt (S × H) p
  have hp := mem_chart_source (S × H) p
  apply contMDiffAt_iff.mpr
  refine ⟨e.symm.continuousAt (e.map_source hp), ?_⟩
  apply contDiffWithinAt_id.congr_of_eventuallyEq_of_mem
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := U) p] with z hz
    exact writtenInExtChartAt_chartAt_symm_comp (I := U) p hz
  · exact ⟨_,rfl⟩

theorem smooth_base : ContMDiff M IB ∞ D.base := fun p => (D.smooth_product_center p).fst

theorem smooth_product (i : S) (p : D.Total) (hp : D.base p ∈ D.dom i) :
    ContMDiffAt M U ∞ (D.product i) p := by
  let j := D.base p
  have h := D.change_reg i j (D.product j p) ⟨hp,D.cover _⟩
  apply (h.comp p (D.smooth_product_center p)).congr_of_eventuallyEq
  filter_upwards [(D.smooth_base p).continuousAt.tendsto.eventually
    ((D.hdom j).mem_nhds (D.cover _))] with q hq
  exact (congrArg (D.product i) ((D.product j).left_inv hq)).symm

theorem smooth_inverse (i : S) (z : S × H) (hz : z.1 ∈ D.dom i) :
    ContMDiffAt U M ∞ (D.product i).symm z := by
  let p := (D.product i).symm z
  let j := D.base p
  have hj : z.1 ∈ D.dom j := (D.product_base i z hz) ▸ D.cover (D.base p)
  have h := D.change_reg j i z ⟨hj,hz⟩
  apply ((D.smooth_inverse_center p).comp z h).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto z).eventually
    (((D.hdom i).inter (D.hdom j)).mem_nhds ⟨hz,hj⟩)] with q hq
  have ht : D.base ((D.product i).symm q) ∈ D.dom j := by
    rw [D.product_base _ _ hq.1]; exact hq.2
  exact ((D.product j).left_inv ht).symm

instance [T2Space S] [T2Space H] : T2Space D.Total := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro p q hpq
  by_cases he : D.base p = D.base q
  · let i := D.base p
    have hp : D.base p ∈ D.dom i := D.cover _
    have hq : D.base q ∈ D.dom i := he ▸ hp
    have hn : D.product i p ≠ D.product i q := fun h => hpq ((D.product i).injOn hp hq h)
    exact (D.smooth_product i p hp).continuousAt.tendsto.disjoint (disjoint_nhds_nhds.mpr hn)
      (D.smooth_product i q hq).continuousAt.tendsto
  · exact (D.smooth_base p).continuousAt.tendsto.disjoint (disjoint_nhds_nhds.mpr he)
      (D.smooth_base q).continuousAt.tendsto

instance [SecondCountableTopology S] [SigmaCompactSpace S] [SecondCountableTopology H] :
    SecondCountableTopology D.Total := by
  let := D.prodCharts
  obtain ⟨s,hs,hcov⟩ : ∃ s, Set.Countable s ∧ ⋃ (x) (_ : x ∈ s), D.dom x = univ :=
    countable_cover_nhds_of_sigmaCompact (fun x => (D.hdom x).mem_nhds (D.cover x))
  rcases isEmpty_or_nonempty H with hem|hy
  · apply ChartedSpace.secondCountable_of_countable_cover (S × H) _
      (Set.countable_empty (α := D.Total))
    exact eq_univ_of_forall fun p => isEmptyElim (D.rep p).2
  let y := Classical.choice hy
  let σ := fun i => (D.product i).symm (i,y)
  apply ChartedSpace.secondCountable_of_countable_cover (S × H) _ (hs.image σ)
  apply eq_univ_of_forall
  intro p
  have h : D.base p ∈ ⋃ (x) (_ : x ∈ s), D.dom x := hcov ▸ mem_univ _
  obtain ⟨x,hx,hp⟩ := mem_iUnion₂.mp h
  refine mem_iUnion₂.mpr ⟨σ x,mem_image_of_mem _ hx,?_⟩
  change D.base p ∈ D.dom (D.base ((D.product x).symm (x,y)))
  rwa [D.product_base x (x,y) (D.cover _)]

private def changes (r : WithTop ℕ∞) [IsManifold IB r S] [IsManifold J r H] :
    Pregroupoid (S × H) where
  property f s := ContMDiffOn U U r f s
  comp hf hg _ _ _ := hg.comp (hf.mono inter_subset_left) (fun _ h => h.2)
  id_mem := contMDiff_id.contMDiffOn
  locality _ h := contMDiffOn_of_locally_contMDiffOn h
  congr _ e hf := hf.congr e

theorem manifold (r : WithTop ℕ∞) [IsManifold IB r S] [IsManifold J r H]
    (hs : ∀ i j, ∀ z : S × H, z.1 ∈ D.dom i ∩ D.dom j →
      ContMDiffAt U U r ((D.product i) ∘ (D.product j).symm) z) :
    IsManifold M r D.Total := by
  let := D.prodCharts
  let groupoid := (changes (B := B) (E := E) (S := S) (H := H) r).groupoid
  let : @HasGroupoid (S × H) _ D.Total _ D.prodCharts groupoid := by
    constructor
    intro e e' he he'
    change e ∈ ⋃ (c : PartialEquiv D.Total (S × H)) (h : c ∈ D.core.atlas),
      {D.core.openPartialHomeomorph c h} at he
    change e' ∈ ⋃ (c : PartialEquiv D.Total (S × H)) (h : c ∈ D.core.atlas),
      {D.core.openPartialHomeomorph c h} at he'
    simp only [mem_iUnion,mem_singleton_iff] at he he'
    obtain ⟨c,hc,rfl⟩ := he
    obtain ⟨d,hd,rfl⟩ := he'
    obtain ⟨i,rfl⟩ := (show c ∈ range D.product from hc)
    obtain ⟨j,rfl⟩ := (show d ∈ range D.product from hd)
    constructor
    · intro z hz
      change z ∈ ((D.product i).symm.trans (D.product j)).source at hz
      rw [D.change_source] at hz
      exact (hs j i z hz.1).contMDiffWithinAt
    · intro z hz
      change z ∈ ((D.product j).symm.trans (D.product i)).source at hz
      rw [D.change_source] at hz
      exact (hs i j z hz.1).contMDiffWithinAt
  rw [modelWithCornersSelf_prod]
  refine { StructureGroupoid.HasGroupoid.comp (G₁ := contDiffGroupoid r U)
    (H₃ := D.Total) groupoid ?_ with }
  intro e he
  rw [isLocalStructomorphOn_contDiffGroupoid_iff]
  exact he


variable [FiniteDimensional ℂ B] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,B) ⊤ S] [IsManifold 𝓘(ℂ,E) ⊤ H]

theorem manifold_complex :
    IsManifold 𝓘(ℂ,B × E) ⊤ D.Total := by
  apply D.manifold
  intro i j z hz
  have hm : IsManifold ((𝓘(ℂ,B)).prod 𝓘(ℂ,E)) ⊤ (S × H) := inferInstance
  let : ChartedSpace (B × E) (S × H) := prodChartedSpace B S E H
  let : IsManifold 𝓘(ℂ,B × E) ⊤ (S × H) := by
    rw [modelWithCornersSelf_prod]; exact hm
  rw [← modelWithCornersSelf_prod]
  apply analytic_of_hol_near
  filter_upwards [(continuous_fst.tendsto z).eventually
    (((D.hdom i).inter (D.hdom j)).mem_nhds hz)] with y hy
  rw [modelWithCornersSelf_prod]
  exact (D.change_reg i j y hy).mdifferentiableAt (by simp)

end AssociatedCharts
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
