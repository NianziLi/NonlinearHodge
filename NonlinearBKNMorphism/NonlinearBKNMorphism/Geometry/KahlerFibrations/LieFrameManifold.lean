import NonlinearBKNMorphism.Geometry.KahlerFibrations.LieFrameCore
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexAnalytic

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open TopologicalSpace

variable {𝕜 B E S X Y H F : Type} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [TopologicalSpace Y]
  [Group F] [Group H] [TopologicalSpace H] [ChartedSpace E H]
  {ρ : F →* (Y ≃ₜ Y)} {f : X → S} {A : FrameAtlas ρ f}

namespace LieFrames
variable (D : LieFrames 𝕜 B E H A)
local notation "IB" => 𝓘(𝕜,B)
local notation "J" => 𝓘(𝕜,E)
local notation "M" => 𝓘(𝕜,B × E)
local notation "U" => ModelWithCorners.prod 𝓘(𝕜,B) (𝓘(𝕜,E))

variable [LieGroup 𝓘(𝕜,E) ∞ H]

instance [T2Space S] [T2Space H] : T2Space D.Total := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro p q hpq
  by_cases he : D.base p = D.base q
  · let i := D.base p
    have hp : D.base p ∈ A.U i := A.hcover _
    have hq : D.base q ∈ A.U i := he ▸ hp
    have hn : D.product i p ≠ D.product i q := fun h => hpq ((D.product i).injOn hp hq h)
    exact (D.smooth_product i p hp).continuousAt.tendsto.disjoint (disjoint_nhds_nhds.mpr hn)
      (D.smooth_product i q hq).continuousAt.tendsto
  · exact (D.smooth_base p).continuousAt.tendsto.disjoint (disjoint_nhds_nhds.mpr he)
      (D.smooth_base q).continuousAt.tendsto

instance [SecondCountableTopology S] [SigmaCompactSpace S] [SecondCountableTopology H] :
    SecondCountableTopology D.Total := by
  let := D.prodCharts
  obtain ⟨s,hs,hcov⟩ : ∃ s, Set.Countable s ∧ ⋃ (x) (_ : x ∈ s), A.U x = univ :=
    countable_cover_nhds_of_sigmaCompact (fun x => (A.hU x).mem_nhds (A.hcover x))
  let σ := fun i => (D.product i).symm (i,1)
  apply ChartedSpace.secondCountable_of_countable_cover (S × H) _ (hs.image σ)
  apply eq_univ_of_forall
  intro p
  have h : D.base p ∈ ⋃ (x) (_ : x ∈ s), A.U x := hcov ▸ mem_univ _
  obtain ⟨x,hx,hp⟩ := mem_iUnion₂.mp h
  refine mem_iUnion₂.mpr ⟨σ x,mem_image_of_mem _ hx,?_⟩
  change D.base p ∈ A.U (D.base ((D.product x).symm (x,1)))
  rwa [D.product_base x (x,1) (A.hcover _)]

private def changes (r : WithTop ℕ∞) [IsManifold IB r S] [IsManifold J r H] :
    Pregroupoid (S × H) where
  property f s := ContMDiffOn U U r f s
  comp hf hg _ _ _ := hg.comp (hf.mono inter_subset_left) (fun _ h => h.2)
  id_mem := contMDiff_id.contMDiffOn
  locality _ h := contMDiffOn_of_locally_contMDiffOn h
  congr _ e hf := hf.congr e

theorem manifold (r : WithTop ℕ∞) [IsManifold IB r S] [IsManifold J r H]
    (hs : ∀ i j, ∀ z : S × H, z.1 ∈ A.U i ∩ A.U j →
      ContMDiffAt U U r ((D.product i) ∘ (D.product j).symm) z) :
    IsManifold M r D.Total := by
  let := D.prodCharts
  let G := (changes (𝕜 := 𝕜) (B := B) (E := E) (S := S) (H := H) r).groupoid
  let : @HasGroupoid (S × H) _ D.Total _ D.prodCharts G := by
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
    (H₃ := D.Total) G ?_ with }
  intro e he
  rw [isLocalStructomorphOn_contDiffGroupoid_iff]
  exact he

theorem manifold_infty [IsManifold IB ∞ S] : IsManifold M ∞ D.Total :=
  D.manifold ∞ D.change_reg

end LieFrames

/-- Upgrade regularity of local product changes to the analytic atlas order. -/
theorem analytic_of_hol_near {E F X Y : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ⊤ X]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ⊤ Y]
    {f : X → Y} {x : X} (h : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f y) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ⊤ f x := by
  let := NormedSpace.restrictScalars ℝ ℂ E
  let := NormedSpace.restrictScalars ℝ ℂ F
  let : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  let u := chartAt E x
  let v := chartAt F (f x)
  have hx : x ∈ u.source := mem_chart_source _ _
  have hu : u x ∈ u.target := u.map_source hx
  have hv : f x ∈ v.source := mem_chart_source _ _
  have ht : Tendsto u.symm (𝓝 (u x)) (𝓝 x) := by
    simpa only [u.left_inv hx] using (u.symm.continuousAt hu).tendsto
  have dg : ∀ᶠ y in 𝓝 (u x), DifferentiableAt ℂ (v ∘ f ∘ u.symm) y := by
    filter_upwards [u.open_target.mem_nhds hu,ht.eventually h,
      (h.self_of_nhds.continuousAt.tendsto.comp ht).eventually (v.open_source.mem_nhds hv)]
      with y hy hd hv'
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((mdifferentiable_chart (I := 𝓘(ℂ,F)) (f x)).mdifferentiableAt hv').comp y
       (hd.comp y ((mdifferentiable_chart (I := 𝓘(ℂ,E)) x).mdifferentiableAt_symm hy)))
  obtain ⟨W,hW,oW,hxW⟩ := mem_nhds_iff.mp dg
  have da := MultiComplexRegularity.differentiableOn_analyticOnNhd oW
    (show DifferentiableOn ℂ (v ∘ f ∘ u.symm) W from
      fun y hy => (hW hy).differentiableWithinAt)
  have df := (da.contDiffOn (n := ⊤) oW.uniqueDiffOn).contDiffAt (oW.mem_nhds hxW)
  exact contMDiffAt_iff.mpr ⟨h.self_of_nhds.continuousAt,by
    simpa [u,v,mfld_simps] using (df.contDiffWithinAt (s := range 𝓘(ℂ,E)))⟩

namespace LieFrames
variable [NormedSpace ℂ B] [NormedSpace ℂ E]
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,B) ⊤ S] [IsManifold 𝓘(ℂ,E) ⊤ H] [LieGroup 𝓘(ℂ,E) ∞ H]

theorem manifold_complex (D : LieFrames ℂ B E H A) :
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
    (((A.hU i).inter (A.hU j)).mem_nhds hz)] with y hy
  rw [modelWithCornersSelf_prod]
  exact (D.change_reg i j y hy).mdifferentiableAt (by simp)

end LieFrames
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
