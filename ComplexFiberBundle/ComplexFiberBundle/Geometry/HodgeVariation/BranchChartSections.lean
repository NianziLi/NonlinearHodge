import ComplexFiberBundle.Geometry.HodgeVariation.ModelFibrationCharts
import ComplexFiberBundle.Geometry.HodgeVariation.GeometricComponentChart
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FamilyParam

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Δ : Type*} {A : Δ → Type*} {r : ∀ d, Plots (A d)}
  {U : Type*} [TopologicalSpace U] {M : ComplexBase U}

/-- Covering the disjoint union by geometric charts also covers every
component in its own analytic structure. -/
theorem component_atlas (hr : ∀ d, ParamStable (r d))
    (hl : ∀ d, Descent.Local (r d))
    (h : ∀ z, ∃ C : GeometricChart (sumPlots r), z ∈ range C.c)
    (d : Δ) (x : A d) : ∃ C : GeometricChart (r d), x ∈ range C.c := by
  obtain ⟨C,t,ht⟩ := h ⟨d,x⟩
  obtain ⟨k,B,b,z,hz,_,_,he⟩ := component_chart hr hl C t
  have e := he.self_of_nhds.2
  rw [hz,coord_self,coord_self,ht] at e
  have ek : d = k := congrArg Sigma.fst e
  subst k
  exact ⟨B,b,(eq_of_heq (Sigma.mk.inj e).2).symm⟩

/-- Inverse images of plot-open sets under sections are open in the
ordinary topology of the complex base. -/
private theorem section_near {Y : Type*} {s : Plots Y} {W : Set U} (ho : IsOpen W)
    {σ : W → Y} (hs : ∀ (T : Parameter) (a : T.Pts → W), M.plots T (fun t => (a t).val) →
      Saturated s T (fun t => σ (a t))) {V : Set Y} (hv : PlotOpen s V)
    {u : U} (hu : u ∈ W) (hx : σ ⟨u,hu⟩ ∈ V) :
    ∀ᶠ y in 𝓝 u, ∃ hy : y ∈ W, σ ⟨y,hy⟩ ∈ V := by
  let a := M.c u
  have ha : u ∈ a.source := M.mem u
  let D := a.target ∩ a.symm ⁻¹' W
  have hd : IsOpen D := a.symm.isOpen_inter_preimage ho
  have hm : a u ∈ D :=
    ⟨a.map_source ha,show a.symm (a u) ∈ W by rw [a.left_inv ha]; exact hu⟩
  let T := openParam D hd
  let b : T.Pts → W := fun t => ⟨a.symm t.val,t.property.2⟩
  have hb : M.plots T (fun t => (b t).val) := by
    refine ⟨a.symm.continuousOn.comp_continuous continuous_subtype_val
      (fun t => t.property.1),?_⟩
    intro t i hi
    refine ⟨(M.c i) ∘ a.symm,?_,Eventually.of_forall (fun _ => rfl)⟩
    filter_upwards [(a.symm.isOpen_inter_preimage (M.c i).open_source).eventually_mem
      (show t.val ∈ a.target ∩ a.symm ⁻¹' (M.c i).source from
        ⟨t.property.1,hi⟩)] with z hz
    exact M.change u i z hz.1 hz.2
  have hopen := saturated_preimage_open hv (hs T b hb)
  have hm' : σ (b ⟨_,hm⟩) ∈ V := by
    rw [show b ⟨_,hm⟩ = ⟨u,hu⟩ from Subtype.ext (a.left_inv ha)]
    exact hx
  have hnear : Subtype.val '' {t : T.Pts | σ (b t) ∈ V} ∈ 𝓝 (a u) :=
    hd.isOpenMap_subtype_val.image_mem_nhds (hopen.mem_nhds hm')
  filter_upwards [a.open_source.mem_nhds ha,(a.continuousAt ha).eventually hnear]
    with y hy h
  obtain ⟨t,ht,et⟩ := h
  have he : (b t).val = y := (congrArg a.symm et).trans (a.left_inv hy)
  exact ⟨he ▸ (b t).property,by rw [show (⟨y,_⟩ : W) = b t from Subtype.ext he.symm]; exact ht⟩

open private component_saturated from ComplexFiberBundle.Geometry.HodgeVariation.GeometricComponentChart

theorem component_sections (hr : ∀ d, ParamStable (r d)) (hl : ∀ d, Descent.Local (r d))
    {p : (Σ i, A i) → U} (h : ChartSections (sumPlots r) p M) (d : Δ) :
    ChartSections (r d) (p ∘ Sigma.mk d) M := by
  intro z
  obtain ⟨W,hW,hz,σ,he,hp,hq⟩ := h ⟨d,z⟩
  have hd : σ ⟨_,hz⟩ ∈ {x | x.1 = d} := by rw [he]; rfl
  obtain ⟨V,hV,hVo,hm⟩ := mem_nhds_iff.mp
    (section_near hW hq (sumPlots.component_open (r := r) d) hz hd)
  choose j hj using fun t : V => hV t.property
  let b : V → W := fun t => ⟨t.val,j t⟩
  have hex (t : V) : ∃ x : A d, Sigma.mk d x = σ (b t) := by
    have hd' : (σ (b t)).1 = d := hj t
    generalize σ (b t) = y at hd' ⊢
    obtain ⟨k,x⟩ := y
    change k = d at hd'
    subst k
    exact ⟨x,rfl⟩
  choose f hf using hex
  refine ⟨V,hVo,hm,f,?_,?_,?_⟩
  · have e : Sigma.mk d (f ⟨p ⟨d,z⟩,hm⟩) = ⟨d,z⟩ := (hf _).trans he
    exact eq_of_heq (Sigma.mk.inj e).2
  · intro t
    exact (congrArg p (hf t)).trans (hp (b t))
  · intro T a ha
    apply component_saturated hr (hl d)
    simp only [hf]
    exact hq T (b ∘ a) ha

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
