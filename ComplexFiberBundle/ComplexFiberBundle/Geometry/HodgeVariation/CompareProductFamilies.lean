import ComplexFiberBundle.Geometry.HodgeVariation.ProductGerms

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open DiskMotion DiskMotion.LocalDirections TrimmedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates SurfaceMarking
open SurfaceMarking.MarkedSeparation

variable {X Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Z] {A : Type*} {V : A → Set Z} {ι : Type}
  {D : CurveDisks X ι}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]


namespace ProductComparison

theorem coord_change {a b : OpenPartialHomeomorph X ℂ} {x : X}
    (ha : Adapted a x) (hb : Adapted b x) :
    AnalyticAt ℂ (a.symm.trans b) (a x) := by
  have h : AnalyticAt ℂ ((chartAt ℂ x) ∘ Homeomorph.refl X ∘ (chartAt ℂ x).symm)
      (chartAt ℂ x x) := by
    apply (analyticAt_id (𝕜 := ℂ)).congr
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds
      ((chartAt ℂ x).map_source (mem_chart_source ℂ x))] with z hz
    exact ((chartAt ℂ x).right_inv hz).symm
  exact (adapted_iff (f := Homeomorph.refl X) ha hb).mpr h

variable [ChartedSpace ℂ Z] [T2Space X] [CompactSpace X] [T2Space Z] [CompactSpace Z]
  [Fintype ι] [FiniteDimensional ℂ W] {g : ℕ}
  {P : LocalDirections D (Fin (Module.finrank ℂ D.tangentAtlas.H1))} (E : P.cover.Embeddings)

set_option maxHeartbeats 2400000
theorem compare_products
    (h : ComplexAtlas X) (hg : HasGenus X g) (h2 : 2 ≤ g)
    (L : ((ι → DiskAlgebra) × (Fin (Module.finrank ℂ D.tangentAtlas.H1) → ℂ))
        ≃L[ℂ] ↥D.tangentAtlas.cocycles)
    (hL : ∀ x, L x = D.tangentAtlas.delta x.1 +
      ∑ k, x.2 k • D.cocycle (D.potential_is_primitive (P.a k)))
    (R : RelativeCover V W (W × Z)) (hp : R.p = Prod.fst) (hm : ∀ z, R.m z = (0,z))
    (ho : ∀ i, IsOpen (V i)) (hv : ∀ z, ∃ i, z ∈ V i)
    (f : Z ≃ₜ X) (hf : HolomorphicMap f) (hi : HolomorphicMap f.symm) :
    let I := Fin (Module.finrank ℂ D.tangentAtlas.H1)
    ∃ (t : W → I → ℂ) (e : W → Z ≃ₜ X),
      t 0 = 0 ∧ AnalyticAt ℂ t 0 ∧ e 0 = f ∧
      (∀ z, ContinuousAt (fun q : W × Z => e q.1 q.2) (0,z)) ∧
      (∀ x, ContinuousAt (fun q : W × X => (e q.1).symm q.2) (0,x)) ∧
      ∀ z, ∃ i j, z ∈ V i ∧ f z ∈ P.domain j ∧ Corresponds (R.E i) (E.chart j) t e z := by
  let _ : ConnectedSpace X := hg.1
  obtain ⟨k,F,s,hs,ha,hmatch⟩ := solve_with_identification E h hg h2 L hL R ho hv f hf hi
  let Q := R.recenter f hf hi h
  let N := DiskRefinement.targetFamily (M := P.cover) F E
  let t := fun w => (s w).2
  obtain ⟨e,he,hc,hc',he'⟩ := glue_products (F.sourceFamily Q) N f hp rfl
    (fun x => hm _) (fun _ => rfl) hs ha hmatch
  have ht : AnalyticAt ℂ t 0 := analyticAt_snd.comp ha
  have ht₀ : t 0 = 0 := congrArg Prod.snd hs
  refine ⟨t,e,ht₀,ht,he,hc,hc',?_⟩
  intro z
  obtain ⟨i,hz⟩ := F.disks.cover (f z)
  have hs' := F.inner_mem i (DiskFamily.inner_large (DiskFamily.inner_up hz))
  have hz' : z ∈ V (F.source i) := by
    have h' : f.symm (f z) ∈ V (F.source i) := hs'.2
    rwa [f.symm_apply_apply] at h'
  refine ⟨F.source i,F.index i,hz',hs'.1,?_⟩
  let φ := (Q.e (F.source i)).symm.trans (F.disks.e i)
  let ψ := (F.φ i).toOpenPartialHomeomorph
  have hq := Q.adapted (F.source i) (f z) hs'.2
  have hq' : Adapted (F.disks.e i) (f z) :=
    ⟨hz.1,(F.disks.d i).inverse _ hz.1,(F.disks.d i).forward _ hz.1⟩
  have hc₀ : (Q.E (F.source i) (0,z)).2 = Q.e (F.source i) (f z) := by
    have hh := Q.center (F.source i) (f z) hs'.2
    have he₀ : Q.m (f z) = (0,z) := by
      change R.m (f.symm (f z)) = _
      rw [f.symm_apply_apply,hm]
    rw [he₀] at hh
    exact congrArg Prod.snd hh
  apply Corresponds.rewrite (φ := φ) (ψ := ψ) (he' z i hz)
    ht.continuousAt (hc z) (hc' _)
  · rw [hc₀]
    exact coord_change hq hq'
  · rw [hc₀,show φ (Q.e (F.source i) (f z)) = F.disks.e i (f z) from
      congrArg (F.disks.e i) ((Q.e _).left_inv hq.1)]
    exact coord_change hq' hq
  · exact (analyticAt_id.sub analyticAt_const).mul analyticAt_const
  · change AnalyticAt ℂ (F.φ i).symm _
    rw [show ⇑(F.φ i).symm = (fun z => z * F.scale i + F.center i) from funext (F.φ_symm_apply i)]
    exact (analyticAt_id.mul analyticAt_const).add analyticAt_const

end ProductComparison
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
