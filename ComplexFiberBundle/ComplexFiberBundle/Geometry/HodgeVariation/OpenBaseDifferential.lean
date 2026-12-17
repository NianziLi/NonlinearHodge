import ComplexFiberBundle.Geometry.HodgeVariation.GeometricComponentChart

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

private abbrev localParam {n : ℕ} (U : Set (Coord n)) (ho : IsOpen U) : Parameter where
  dim := n
  region := U
  region_analytic := by
    intro x hx
    exact ⟨U,ho,hx,1,fun _ => 0,by fun_prop,fun _ ht => ⟨fun _ => rfl,fun _ => ht⟩⟩

variable {S : Type*} [TopologicalSpace S] {U : Set S}
    {N : ComplexBase S} {M : ComplexBase ↥U}

/-- The chart of an open base with the same analytic families can differ
from the original chart. Its differential is canonically invertible. -/
theorem base_coordinate_change (ho : IsOpen U)
    (hf : ComplexBase.Hol M N Subtype.val)
    (hb : ∀ (P : Parameter) (b : P.Pts → ↥U), N.plots P (fun t => (b t).val) → M.plots P b)
    (x : ↥U) :
    ∃ F : Coord (M.dim x) → Coord (N.dim x.val),
      DifferentiableAt ℂ F (M.c x x) ∧ Function.Bijective (fderiv ℂ F (M.c x x)) ∧
      ∀ y ∈ (M.c x).source, F (M.c x y) = N.c x.val y.val := by
  let i := M.c x
  let a := N.c x.val
  let F : Coord (M.dim x) → Coord (N.dim x.val) := fun z => a (i.symm z).val
  have hi : x ∈ i.source := M.mem x
  have ha : x.val ∈ a.source := N.mem x.val
  have eF : ∀ y ∈ i.source, F (i y) = a y.val := by
    intro y hy
    simp only [F,i.left_inv hy]
  have dF : DifferentiableAt ℂ F (i x) := by
    apply hf.2 x x.val _ (i.map_source hi)
    change (i.symm (i x)).val ∈ a.source
    rw [i.left_inv hi]
    exact ha
  let V := a.target ∩ a.symm ⁻¹' U
  have hV : IsOpen V := a.symm.isOpen_inter_preimage ho
  have hx : a x.val ∈ V :=
    ⟨a.map_source ha,show a.symm (a x.val) ∈ U by rw [a.left_inv ha]; exact x.property⟩
  let b := fun t : V => (⟨a.symm t.val,t.property.2⟩ : ↥U)
  have hq : M.plots (localParam V hV) b := by
    apply hb
    refine ⟨a.symm.continuousOn.comp_continuous continuous_subtype_val
      (fun t => t.property.1),?_⟩
    intro t s hs
    have hv := a.symm.isOpen_inter_preimage (N.c s).open_source
    refine ⟨(N.c s) ∘ a.symm,?_,Eventually.of_forall (fun _ => rfl)⟩
    filter_upwards [hv.eventually_mem (show t.val ∈ a.target ∩ a.symm ⁻¹' (N.c s).source from
      ⟨t.property.1,hs⟩)] with z hz
    exact N.change x.val s z hz.1 hz.2
  let t : V := ⟨a x.val,hx⟩
  have eb : b t = x := Subtype.ext (a.left_inv ha)
  have hm : b t ∈ i.source := by rw [eb]; exact hi
  obtain ⟨g,hg,eg⟩ := hq.2 t x hm
  have hg₀ : g (a x.val) = i x := eg.self_of_nhds.trans (congrArg i eb)
  have dg : DifferentiableAt ℂ g (a x.val) := hg.self_of_nhds
  have he : ∀ᶠ z in 𝓝 (a x.val), ∃ y : ↥U, y ∈ i.source ∧
      g z = i y ∧ y.val = a.symm z ∧ z ∈ a.target := by
    have hr := (hq.1.continuousAt (x := t)).eventually (i.open_source.eventually_mem hm)
    have hj := hV.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds (hr.and eg)
    filter_upwards [hj] with z hz
    obtain ⟨u,⟨hu,hu'⟩,rfl⟩ := hz
    exact ⟨b u,hu,hu',rfl,u.property.1⟩
  have h₁ : F ∘ g =ᶠ[𝓝 (a x.val)] id := by
    filter_upwards [he] with z hz
    obtain ⟨y,hy,hy',ey,hz⟩ := hz
    change F (g z) = z
    rw [hy',eF y hy,ey,a.right_inv hz]
  have h₂ : g ∘ F =ᶠ[𝓝 (i x)] id := by
    have hlim : Tendsto F (𝓝 (i x)) (𝓝 (a x.val)) := by
      rw [← eF x hi]
      exact dF.continuousAt.tendsto
    have hs : Tendsto (fun z => (i.symm z).val) (𝓝 (i x)) (𝓝 x.val) := by
      simpa only [Function.comp_apply,i.left_inv hi] using!
        (continuous_subtype_val.continuousAt.comp (i.symm.continuousAt (i.map_source hi))).tendsto
    filter_upwards [hlim.eventually he,i.open_target.eventually_mem (i.map_source hi),
      hs.eventually (a.open_source.eventually_mem ha)] with z hz ht hs'
    obtain ⟨y,_,hy,ey,_⟩ := hz
    have ey' : y = i.symm z := Subtype.ext (ey.trans (a.left_inv hs'))
    exact hy.trans ((congrArg i ey').trans (i.right_inv ht))
  have dF' : DifferentiableAt ℂ F (g (a x.val)) := by rw [hg₀]; exact dF
  have dg' : DifferentiableAt ℂ g (F (i x)) := by rw [eF x hi]; exact dg
  have hfg := (dF'.hasFDerivAt.comp _ dg.hasFDerivAt).fderiv
  have hgf := (dg'.hasFDerivAt.comp _ dF.hasFDerivAt).fderiv
  rw [h₁.fderiv_eq,fderiv_id,hg₀] at hfg
  rw [h₂.fderiv_eq,fderiv_id,eF x hi] at hgf
  refine ⟨F,dF,⟨?_,?_⟩,eF⟩
  · have left : Function.LeftInverse (fderiv ℂ g (a x.val)) (fderiv ℂ F (i x)) :=
      fun v => (DFunLike.congr_fun hgf v).symm
    exact left.injective
  · exact fun v => ⟨fderiv ℂ g (a x.val) v,(DFunLike.congr_fun hfg v).symm⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
