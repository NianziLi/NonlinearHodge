import ComplexFiberBundle.Geometry.PeriodMaps.RelativeHorizontalAtlases

noncomputable section
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open Filter Set Topology

namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

namespace FrameCover

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

theorem comap_homeo_cancel (A : FrameCover Y) (e : Z ≃ₜ Y) :
    (A.comap e e.continuous).comap e.symm e.symm.continuous = A := by
  cases A
  simp only [comap, Set.preimage, Homeomorph.apply_symm_apply, Set.mem_ofPred_eq, Set.ofPred_mem_eq]

theorem relative_homeo_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : FrameCover Y) (e : Z ≃ₜ Y) (p : Y → E) (B : Set E) :
    (A.comap e e.continuous).relativeOn (p ∘ e) B ↔ A.relativeOn p B := by
  refine ⟨fun h => ?_,A.pullRelative e e.continuous⟩
  have hh := (A.comap e e.continuous).pullRelative e.symm e.symm.continuous h
  rw [A.comap_homeo_cancel,show (p ∘ e) ∘ e.symm = p by
    ext y; simp only [Function.comp_apply,Homeomorph.apply_symm_apply]] at hh
  exact hh

theorem absolute_homeo_iff (A : FrameCover Y) (e : Z ≃ₜ Y) (W : Set Y) :
    (A.comap e e.continuous).absoluteOn (e ⁻¹' W) ↔ A.absoluteOn W := by
  refine ⟨fun h => ?_,A.pullAbsolute e e.continuous⟩
  have hh := (A.comap e e.continuous).pullAbsolute e.symm e.symm.continuous h
  rw [A.comap_homeo_cancel,show e.symm ⁻¹' (e ⁻¹' W) = W by
    ext y; simp only [Set.mem_preimage,Homeomorph.apply_symm_apply]] at hh
  exact hh

end FrameCover

namespace ProductMark

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {f : X → S} {s : S}

section Pullback
variable {E : Type*} [TopologicalSpace E] (D : ProductMark f s) (u : E → ↥D.U)

/-- The pullback of the original family along the chosen parameter map. -/
abbrev ActualPullback := {q : E × X // f q.2 = (u q.1).val}

def actualProj (x : D.ActualPullback u) : E := x.val.1

theorem continuous_actualProj : Continuous (D.actualProj u) :=
  continuous_fst.comp continuous_subtype_val

def actualInclusion (t : E) (y : CurveFiber f (u t).val) : D.ActualPullback u :=
  ⟨(t,y.val),y.property⟩

theorem continuous_actualInclusion (t : E) : Continuous (D.actualInclusion u t) :=
  (continuous_const.prodMk continuous_subtype_val).subtype_mk _

/-- The product marking gives a topological trivialization of the
pullback, keeping the parameter and applying its fiber marking. -/
def actualHomeo (hu : Continuous u) : (E × CurveFiber f s) ≃ₜ D.ActualPullback u where
  toFun q := D.actualInclusion u q.1 (D.homeo (u q.1) q.2)
  invFun z := (z.val.1, (D.homeo (u z.val.1)).symm ⟨z.val.2,z.property⟩)
  left_inv q := Prod.ext rfl ((D.homeo (u q.1)).symm_apply_apply q.2)
  right_inv z := Subtype.ext (Prod.ext rfl (congrArg Subtype.val
    ((D.homeo (u z.val.1)).apply_symm_apply ⟨z.val.2,z.property⟩)))
  continuous_toFun := by
    have ht : Continuous (fun q : E × CurveFiber f s => (D.F (u q.1,q.2)).val) :=
      continuous_subtype_val.comp (D.forward.comp ((hu.comp continuous_fst).prodMk continuous_snd))
    exact (continuous_fst.prodMk ht).subtype_mk _
  continuous_invFun := by
    have hmem (z : D.ActualPullback u) : f z.val.2 ∈ D.U :=
      z.property.symm ▸ (u z.val.1).property
    have hr : Continuous (fun z : D.ActualPullback u =>
        (⟨z.val.2,hmem z⟩ : {x : X // f x ∈ D.U})) :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    exact (D.continuous_actualProj u).prodMk (continuous_snd.comp (D.backward.comp hr))

variable (hu : Continuous u)

theorem actualHomeo_fst (q : E × CurveFiber f s) :
    D.actualProj u (D.actualHomeo u hu q) = q.1 := rfl

theorem actualHomeo_snd (q : E × CurveFiber f s) :
    (D.actualHomeo u hu q).val.2 = (D.homeo (u q.1) q.2).val := rfl

theorem actualHomeo_fiber (t : E) (y : CurveFiber f s) :
    D.actualHomeo u hu (t,y) = D.actualInclusion u t (D.homeo (u t) y) := rfl

/-- Restricting the marked atlas at a parameter gives the actual fiber
atlas pulled back by its marking. This equality includes the weights. -/
theorem actualHomeo_fiber_cover (A : FrameCover (D.ActualPullback u)) (t : E) :
    (A.comap (D.actualHomeo u hu) (D.actualHomeo u hu).continuous).comap
      (fun y => (t, y)) (continuous_const.prodMk continuous_id) =
    (A.comap (D.actualInclusion u t) (D.continuous_actualInclusion u t)).comap
      (D.homeo (u t)) (D.homeo (u t)).continuous := rfl

theorem absolute_iff (A : FrameCover (D.ActualPullback u)) (B : Set E) :
    (A.comap (D.actualHomeo u hu) (D.actualHomeo u hu).continuous).absoluteOn
      (Prod.fst ⁻¹' B) ↔ A.absoluteOn (D.actualProj u ⁻¹' B) :=
  A.absolute_homeo_iff (D.actualHomeo u hu) (D.actualProj u ⁻¹' B)

end Pullback

theorem relative_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : ProductMark f s) (u : E → ↥D.U) (hu : Continuous u)
    (A : FrameCover (D.ActualPullback u)) (B : Set E) :
    (A.comap (D.actualHomeo u hu) (D.actualHomeo u hu).continuous).relativeOn Prod.fst B ↔
      A.relativeOn (D.actualProj u) B :=
  A.relative_homeo_iff (D.actualHomeo u hu) (D.actualProj u) B

end ProductMark

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
end

noncomputable section
open Filter Set Topology
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.FrameCover

variable {Y : Type*} [TopologicalSpace Y] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E]

/-- A cover over the open domain extends to the whole space if we require
the transition laws only over a smaller set with closure in that domain.
All pullbacks living over that smaller set are unchanged. -/
theorem extend_inside (p : Y → E) (hp : Continuous p) (W B : Set E) (hW : IsOpen W)
    (hBW : closure B ⊆ W) (A : FrameCover ↥(p ⁻¹' W)) :
    ∃ A' : FrameCover Y,
      (∀ {Z : Type*} [TopologicalSpace Z] (g : Z → Y) (h : Continuous g)
          (hg : ∀ z, p (g z) ∈ B),
        A'.comap g h = A.comap
          (fun z => ⟨g z,hBW (subset_closure (hg z))⟩) (h.subtype_mk _)) ∧
      (A.relativeOn (fun z => p z.val) W → A'.relativeOn p B) ∧
      (A.absolute → A'.absoluteOn (p ⁻¹' B)) := by
  classical
  have ho : IsOpen (p ⁻¹' W) := hW.preimage hp
  let U (i : Y) : Set Y := if hi : i ∈ p ⁻¹' W then
    Subtype.val '' (A.U ⟨i,hi⟩) else p ⁻¹' (closure B)ᶜ
  let w (i x : Y) := if hi : i ∈ p ⁻¹' W then
    if hx : x ∈ p ⁻¹' W then A.weight ⟨i,hi⟩ ⟨x,hx⟩ else 0 else 0
  have hopen (i : Y) : IsOpen (U i) := by
    unfold U
    split
    · exact ho.isOpenMap_subtype_val _ (A.openU _)
    · exact isClosed_closure.isOpen_compl.preimage hp
  have hmem (i : Y) : i ∈ U i := by
    unfold U
    split
    · rename_i hi
      exact ⟨⟨i,hi⟩,A.mem _,rfl⟩
    · rename_i hi
      exact fun h => hi (hBW h)
  have hu {i x : Y} (hi : i ∈ p ⁻¹' W) (hx : x ∈ p ⁻¹' W) :
      x ∈ U i ↔ (⟨x,hx⟩ : ↥(p ⁻¹' W)) ∈ A.U ⟨i,hi⟩ := by
    rw [show U i = _ from dite_eq_left hi]
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact hy, fun h => ⟨⟨x,hx⟩,h,rfl⟩⟩
  have hw {i x : Y} (hi : i ∈ p ⁻¹' W) (hx : x ∈ p ⁻¹' W) :
      w i x = A.weight ⟨i,hi⟩ ⟨x,hx⟩ := by
    unfold w
    rw [dite_eq_left hi,dite_eq_left hx]
  have hc {i x : Y} (hx : p x ∈ B) (hi : x ∈ U i) : i ∈ p ⁻¹' W := by
    by_contra he
    unfold U at hi
    rw [dite_eq_right he] at hi
    exact hi (subset_closure hx)
  refine ⟨⟨U,w,hopen,hmem⟩,?_,?_,?_⟩
  · intro Z _ g h hg
    have hWg (z : Z) : g z ∈ p ⁻¹' W := hBW (subset_closure (hg z))
    unfold comap
    rw [FrameCover.mk.injEq]
    exact ⟨funext fun i => Set.ext fun z => hu (hWg i) (hWg z),
      funext fun i => funext fun z => hw (hWg i) (hWg z)⟩
  · intro h i j x hx hi hj
    have hxi : x ∈ p ⁻¹' W := hBW (subset_closure hx)
    have hii := hc hx hi
    have hji := hc hx hj
    obtain ⟨a,ha,he⟩ := h ⟨i,hii⟩ ⟨j,hji⟩ ⟨x,hxi⟩ hxi
      ((hu hii hxi).mp hi) ((hu hji hxi).mp hj)
    refine ⟨a,ha,?_⟩
    rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x,hxi⟩,eventually_map]
    filter_upwards [he] with z hz
    rw [hw hii z.property,hw hji z.property]
    exact hz
  · intro h i j x hx hi hj
    have hxi : x ∈ p ⁻¹' W := hBW (subset_closure hx)
    have hii := hc hx hi
    have hji := hc hx hj
    have he := h ⟨i,hii⟩ ⟨j,hji⟩ ⟨x,hxi⟩ ((hu hii hxi).mp hi) ((hu hji hxi).mp hj)
    rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x,hxi⟩,eventually_map]
    filter_upwards [he] with z hz
    rw [hw hii z.property,hw hji z.property,hw hii hxi,hw hji hxi]
    exact hz

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods.FrameCover
end
