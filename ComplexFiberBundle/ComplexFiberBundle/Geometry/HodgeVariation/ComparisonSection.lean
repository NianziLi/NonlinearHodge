import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonSpeed

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}


/-- Local holomorphic sections through the points of the given
holomorphic fibration, tested on the original classifying families.
No derivative, tangent dimension or normal form is prescribed. -/
def HolomorphicSections (A : SmoothProjectiveCurves f) (plots : Plots D) (p : D → S) : Prop :=
  ∀ z : D, ∃ (U : Set S) (_ : IsOpen U) (hz : p z ∈ U) (σ : U → D),
    σ ⟨p z,hz⟩ = z ∧ (∀ t, p (σ t) = t.val) ∧
    ∀ (P : Parameter) (a : P.Pts → U), BasePlot A P (fun t => (a t).val) →
      Saturated plots P (fun t => σ (a t))

private def openParam {n : ℕ} (W : Set (Coord n)) (h : IsOpen W) : Parameter where
  dim := n
  region := W
  region_analytic := by
    intro x hx
    exact ⟨W,h,hx,1,fun _ => 0,by fun_prop,fun _ ht => ⟨fun _ => rfl,fun _ => ht⟩⟩

private theorem base_parameter (A : SmoothProjectiveCurves f)
    {s : S} {U : Set S} (hU : IsOpen U) (hs : s ∈ U) :
    ∃ (W : Set (Coord (A.baseDimension s))) (hW : IsOpen W) (h₀ : 0 ∈ W)
      (b : W → U), BasePlot A (openParam W hW) (fun t => (b t).val) ∧
      b ⟨0,h₀⟩ = ⟨s,hs⟩ ∧ ∀ t, (Common.base A).c s (b t).val = t.val := by
  let R := Common.base A
  let a := R.c s
  have ha : s ∈ a.source := R.mem s
  have h₀ : a s = 0 := by
    change Common.lin _ ((A.localChart s).e s) = 0
    rw [(A.localChart s).center,map_zero]
  let W := a.target ∩ a.symm ⁻¹' U
  have hW : IsOpen W := a.symm.isOpen_inter_preimage hU
  have hm : (0 : Coord (R.dim s)) ∈ W := by
    rw [← h₀]
    exact ⟨a.map_source ha,by rw [Set.mem_preimage,a.left_inv ha];exact hs⟩
  let b := fun t : W => (⟨a.symm t.val,t.property.2⟩ : U)
  refine ⟨W,hW,hm,b,?_,?_,fun t => a.right_inv t.property.1⟩
  · rw [← Common.plots_eq]
    refine ⟨a.symm.continuousOn.comp_continuous continuous_subtype_val
      (fun t => t.property.1),?_⟩
    intro t i hi
    have ho := a.symm.isOpen_inter_preimage (R.c i).open_source
    refine ⟨(R.c i) ∘ a.symm,?_,Eventually.of_forall (fun _ => rfl)⟩
    filter_upwards [ho.eventually_mem (show t.val ∈ a.target ∩ a.symm ⁻¹' (R.c i).source from
      ⟨t.property.1,hi⟩)] with z hz
    exact R.change s i z hz.1 hz.2
  · apply Subtype.ext
    change a.symm 0 = s
    rw [← h₀,a.left_inv ha]

private theorem coord_lift {P : Parameter} (hP : IsOpen P.region)
    (x : P.Pts) {q : P.Pts → Prop} (hq : ∀ᶠ t in 𝓝 x, q t) :
    ∀ᶠ z in 𝓝 x.val, ∃ t : P.Pts, t.val = z ∧ q t := by
  have hh := hP.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hq
  exact (eventually_iff.mpr hh).mono fun _ ⟨t,ht,he⟩ => ⟨t,he,ht⟩

/-- Read a genuine local holomorphic section in an arbitrary
Dolbeault quotient chart. -/
theorem coordinate_section (A : SmoothProjectiveCurves f)
    (p : D → S) (h : HolomorphicSections A plots p)
    (hd : ParamStable plots) (C : GeometricChart plots) (x : C.D.Pts) :
    LocalSection p C x A (p (C.c x)) := by
  obtain ⟨U,hU,h₀,σ,hx,hp,hσ⟩ := h (C.c x)
  obtain ⟨W,hW,hm,b,hb,he,hcoord⟩ := base_parameter A hU h₀
  let P := openParam W hW
  let t : P.Pts := ⟨0,hm⟩
  let q := fun t : P.Pts => σ (b t)
  have hq : Saturated plots P q := hσ P b hb
  have ht : q t = C.c x := (congrArg σ he).trans hx
  have ho := saturated_preimage_open C.open_range hq
  let V := q ⁻¹' range C.c
  let R := paramPart P V ho
  let u : R.Pts := ⟨t.val,t,⟨x,ht.symm⟩,rfl⟩
  have hR : IsOpen R.region := hW.isOpenEmbedding_subtypeVal.isOpenMap _ ho
  obtain ⟨a,ha,ea⟩ := C.inverse_on_plot hd hq
  obtain ⟨g,hg,eg⟩ := ha.2 u
  have ha₀ : a u = x := C.inj ((ea u).trans ht)
  refine ⟨g,eg.self_of_nhds.trans (congrArg Subtype.val ha₀),
    hg.self_of_nhds.restrictScalars ℝ,?_⟩
  filter_upwards [coord_lift hR u eg] with z hz
  obtain ⟨v,rfl,hv⟩ := hz
  refine ⟨a v,hv.symm,?_⟩
  rw [ea,show p (q (pin P V ho v)) = _ from hp (b (pin P V ho v))]
  exact hcoord (pin P V ho v)


end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
