import NonlinearBKNMorphism.Algebra.LieTheory.InvariantProductChart

noncomputable section

open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff

namespace ComplexFiberBundle.Algebra.LieGroups.CosetDescent.CosetBox

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv 2602.13838v3, §5, proof of Proposition 5.28.
   Taking a fibre of the product chart supplies the real Lie group
   structure on the compact subgroup L with its original topology. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [ChartedSpace E H] [IsManifold 𝓘(ℝ,E) ∞ H]
  [LieGroup 𝓘(ℝ,E) ∞ H] {K : Subgroup H} {W V : Submodule ℝ E}
  (B : CosetBox K W V)

/-- The open part of the ambient Lie group covered by the product box. -/
def patch : Set H := B.chart.target ∩ B.chart.symm ⁻¹' (B.base ×ˢ B.fibre)

theorem open_patch : IsOpen B.patch := by
  rw [isOpen_iff_mem_nhds]
  intro h hh
  have ht : ∀ᶠ x in 𝓝 h, B.chart.symm x ∈ B.base ×ˢ B.fibre :=
    (B.chart.symm.continuousAt hh.1).tendsto.eventually
      ((B.open_base.prod B.open_fibre).mem_nhds hh.2)
  exact inter_mem (B.chart.open_target.mem_nhds hh.1) ht

theorem in_patch {w : W} {v : V} (hw : w ∈ B.base) (hv : v ∈ B.fibre) :
    B.chart (w,v) ∈ B.patch := by
  have h := B.source (show (w,v) ∈ B.base ×ˢ B.fibre from ⟨hw,hv⟩)
  refine ⟨B.chart.map_source h,?_⟩
  change B.chart.symm (B.chart (w,v)) ∈ B.base ×ˢ B.fibre
  rw [B.chart.left_inv h]
  exact ⟨hw,hv⟩

theorem coord_symm {h : H} (hp : h ∈ B.patch) :
    B.coord h = (B.chart.symm h).1 := by
  have he := B.coord_eq (B.chart.symm h) hp.2
  rw [B.chart.right_inv hp.1] at he
  exact he

theorem coord_mem {h : H} (hp : h ∈ B.patch) : B.coord h ∈ B.base := by
  rw [B.coord_symm hp]
  exact hp.2.1

theorem representative {h : H} (hp : h ∈ B.patch) :
    (QuotientGroup.mk (B.chart (B.coord h,B.v₀)) : H ⧸ K) = QuotientGroup.mk h := by
  rw [B.coord_symm hp]
  have he : (QuotientGroup.mk (B.chart (B.chart.symm h)) : H ⧸ K) =
      QuotientGroup.mk (B.chart ((B.chart.symm h).1,B.v₀)) :=
    B.same _ hp.2.1 _ hp.2.2
  rw [B.chart.right_inv hp.1] at he
  exact he.symm

theorem smooth_symm_patch {h : H} (hp : h ∈ B.patch) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,W × V) ∞ B.chart.symm h := by
  have hs := B.smooth_inv (B.chart.symm h) hp.2
  rw [B.chart.right_inv hp.1] at hs
  exact hs

private def center (k : K) : H := B.chart (B.w₀,B.v₀) * (k : H)⁻¹
private def toAmbient (k : K) (h : H) : V := (B.chart.symm (B.center k * h)).2
private def fromAmbient (k : K) (v : V) : H := (B.center k)⁻¹ * B.chart (B.w₀,v)

private theorem fromAmbient_mem (k : K) {v : V} (hv : v ∈ B.fibre) :
    B.fromAmbient k v ∈ K := by
  have he : (QuotientGroup.mk (B.center k) : H ⧸ K) =
      QuotientGroup.mk (B.chart (B.w₀,B.v₀)) := by
    symm
    rw [QuotientGroup.eq,center,inv_mul_cancel_left]
    exact K.inv_mem k.property
  exact QuotientGroup.eq.mp (he.trans (B.same _ B.hw₀ _ hv).symm)

private def fromSubgroup (k : K) (v : V) : K := by
  classical
  exact if hv : v ∈ B.fibre then ⟨B.fromAmbient k v,B.fromAmbient_mem k hv⟩ else 1

private theorem val_fromSubgroup (k : K) {v : V} (hv : v ∈ B.fibre) :
    (B.fromSubgroup k v : H) = B.fromAmbient k v := by
  classical
  simp only [fromSubgroup,dif_pos hv]

private theorem smooth_toAmbient (k : K) (h : H) (hp : B.center k * h ∈ B.patch) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ (B.toAmbient k) h := by
  have hm : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun a : H => B.center k * a) h :=
    contMDiffAt_const.mul contMDiffAt_id
  have hs : ContMDiff 𝓘(ℝ,W × V) 𝓘(ℝ,V) ∞ (fun p : W × V => p.2) :=
    contMDiff_iff_contDiff.mpr contDiff_snd
  exact (hs _).comp h ((B.smooth_symm_patch hp).comp h hm)

private theorem smooth_fromSubgroup (k : K) {v : V} (hv : v ∈ B.fibre) :
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (fun t => (B.fromSubgroup k t : H)) v := by
  have hi : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,W × V) ∞ (fun t : V => (B.w₀,t)) v :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.prodMk contDiffAt_id)
  have hm : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (B.fromAmbient k) v :=
    contMDiffAt_const.mul ((B.smooth _ ⟨B.hw₀,hv⟩).comp v hi)
  apply hm.congr_of_eventuallyEq
  filter_upwards [B.open_fibre.mem_nhds hv] with t ht
  exact B.val_fromSubgroup k ht

private def subChart (k : K) : OpenPartialHomeomorph K V where
  toFun h := B.toAmbient k (h : H)
  invFun := B.fromSubgroup k
  source := (fun h : K => B.center k * (h : H)) ⁻¹' B.patch
  target := B.fibre
  map_source' := fun _ hh => hh.2.2
  map_target' := by
    intro v hv
    change B.center k * (B.fromSubgroup k v : H) ∈ B.patch
    rw [B.val_fromSubgroup k hv,fromAmbient,mul_inv_cancel_left]
    exact B.in_patch B.hw₀ hv
  left_inv' := by
    intro h hh
    have hp : B.center k * (h : H) ∈ B.patch := hh
    have hfirst : (B.chart.symm (B.center k * (h : H))).1 = B.w₀ := by
      rw [← B.coord_symm hp,B.invariant _ h]
      exact (B.invariant (B.chart (B.w₀,B.v₀)) k⁻¹).trans
        (B.coord_eq _ ⟨B.hw₀,B.hv₀⟩)
    apply Subtype.ext
    change (B.fromSubgroup k (B.toAmbient k h) : H) = (h : H)
    rw [B.val_fromSubgroup k (show B.toAmbient k h ∈ B.fibre from hp.2.2)]
    unfold fromAmbient toAmbient
    rw [← hfirst]
    change (B.center k)⁻¹ * B.chart (B.chart.symm (B.center k * (h : H))) = (h : H)
    rw [B.chart.right_inv hp.1,inv_mul_cancel_left]
  right_inv' := by
    intro v hv
    change B.toAmbient k (B.fromSubgroup k v : H) = v
    rw [B.val_fromSubgroup k hv,toAmbient,fromAmbient,mul_inv_cancel_left,
      B.chart.left_inv (B.source ⟨B.hw₀,hv⟩)]
  open_source := B.open_patch.preimage (continuous_const.mul continuous_subtype_val)
  open_target := B.open_fibre
  continuousOn_toFun := by
    intro h hh
    exact ((B.smooth_toAmbient k (h : H) hh).continuousAt.comp
      continuous_subtype_val.continuousAt).continuousWithinAt
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_restrict]
    apply continuous_induced_rng.mpr
    have hc : ContinuousOn (fun v => (B.fromSubgroup k v : H)) B.fibre :=
      fun v hv => (B.smooth_fromSubgroup k hv).continuousAt.continuousWithinAt
    exact continuousOn_iff_continuous_restrict.mp hc

/-- The translated vertical charts on the subgroup with its subtype topology. -/
def subgroupCharts : ChartedSpace V K where
  atlas := Set.range B.subChart
  chartAt := B.subChart
  mem_chart_source k := by
    change B.center k * (k : H) ∈ B.patch
    rw [center,mul_assoc,inv_mul_cancel,mul_one]
    exact B.in_patch B.hw₀ B.hv₀
  chart_mem_atlas k := ⟨k,rfl⟩

theorem subgroup_manifold :
    letI := B.subgroupCharts
    IsManifold 𝓘(ℝ,V) ∞ K := by
  letI := B.subgroupCharts
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨i,rfl⟩ := (show e ∈ Set.range B.subChart from he)
  obtain ⟨j,rfl⟩ := (show e' ∈ Set.range B.subChart from he')
  intro v hv
  have hs := (B.smooth_toAmbient j (B.fromSubgroup i v : H) hv.1.2).comp v
    (B.smooth_fromSubgroup i hv.1.1)
  exact (contMDiffAt_iff_contDiffAt.mp hs).contDiffWithinAt

theorem smooth_subtype :
    letI := B.subgroupCharts
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (Subtype.val : K → H) := by
  letI := B.subgroupCharts
  letI : IsManifold 𝓘(ℝ,V) ∞ K := B.subgroup_manifold
  intro k
  let e := chartAt V k
  have hk : k ∈ e.source := mem_chart_source V k
  have hc : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ e e.source :=
    contMDiffOn_chart
  have hh := (B.smooth_fromSubgroup k (e.map_source hk)).comp k
    (hc.contMDiffAt (e.open_source.mem_nhds hk))
  apply hh.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hk] with h hm
  exact congrArg Subtype.val (e.left_inv hm).symm

private theorem smooth_into_subgroup {D F X : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [TopologicalSpace F] [TopologicalSpace X] [ChartedSpace F X]
    {I : ModelWithCorners ℝ D F} {f : X → K}
    (hf : ContMDiff I 𝓘(ℝ,E) ∞ (fun x => (f x : H))) :
    letI := B.subgroupCharts
    ContMDiff I 𝓘(ℝ,V) ∞ f := by
  letI := B.subgroupCharts
  letI : IsManifold 𝓘(ℝ,V) ∞ K := B.subgroup_manifold
  have hc : Continuous f := continuous_induced_rng.mpr hf.continuous
  intro x
  let k := f x
  let e := chartAt V k
  have hk : k ∈ e.source := mem_chart_source V k
  have hs : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ e.symm e.target :=
    contMDiffOn_chart_symm
  have hu : ContMDiffAt I 𝓘(ℝ,V) ∞ (fun y => e (f y)) x := by
    have ha := (B.smooth_toAmbient k (f x : H) hk).comp x (hf x)
    exact ha
  have hd := (hs.contMDiffAt (e.open_target.mem_nhds (e.map_source hk))).comp x hu
  apply hd.congr_of_eventuallyEq
  filter_upwards [(hc.tendsto x).eventually (e.open_source.mem_nhds hk)] with y hy
  exact (e.left_inv hy).symm

/-- Multiplication and inversion restrict smoothly to the compact subgroup. -/
theorem subgroup_lieGroup :
    letI := B.subgroupCharts
    LieGroup 𝓘(ℝ,V) ∞ K := by
  letI := B.subgroupCharts
  letI : IsManifold 𝓘(ℝ,V) ∞ K := B.subgroup_manifold
  have hi : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (Subtype.val : K → H) := B.smooth_subtype
  have hm : ContMDiff (𝓘(ℝ,V).prod 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞
      (fun p : K × K => p.1 * p.2) :=
    B.smooth_into_subgroup (f := fun p : K × K => p.1 * p.2)
      ((hi.comp contMDiff_fst).mul (hi.comp contMDiff_snd))
  have hn : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (fun k : K => k⁻¹) :=
    B.smooth_into_subgroup (f := fun k : K => k⁻¹) hi.inv
  exact { contMDiff_mul := hm, contMDiff_inv := hn }

end ComplexFiberBundle.Algebra.LieGroups.CosetDescent.CosetBox

end
