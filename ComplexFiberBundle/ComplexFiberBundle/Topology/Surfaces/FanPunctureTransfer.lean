import ComplexFiberBundle.Topology.Surfaces.PolygonSurfacePointMotion

/-!
Transport the cellular pairs of the polygon to a homeomorphic surface.
The punctured pair has a strong deformation retraction, both with the
ambient codomain and as a relative homotopy in the actual complement.
-/

noncomputable section
open NzLean.HolomorphicConnections.PolygonFace
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan

variable {g : ℕ} {S : Type*} [TopologicalSpace S] (F : Space g .polygon ≃ₜ S)

/-- The transported deleted subcomplex. -/
def removed (A : Cut g) : Set S := F '' deleted .polygon A

theorem removed_iff (A : Cut g) (x : Space g .polygon) :
    F x ∈ removed F A ↔ x ∈ deleted .polygon A :=
  F.injective.mem_set_image

theorem removed_q_iff (A : Cut g) (x : Space g .disk) :
    F (q g x) ∈ removed F A ↔ x ∈ deleted .disk A :=
  (removed_iff F A _).trans (q_deleted A x)

theorem removed_absolute : removed F .absolute = ∅ := Set.image_empty _

theorem removed_graph : removed F .graph = F '' skeleton g .polygon := rfl

theorem graph_subset_removed (p : Inside g) :
    removed F .graph ⊆ removed F (.punctured p) := by
  rintro _ ⟨x,⟨b,rfl⟩,rfl⟩
  exact ⟨.rim b,trivial,rfl⟩

/-- Coordinate zero sets in the disk are closed before taking the quotient. -/
private theorem coord_closed (i : Node g) :
    IsClosed {x : Disk g | x.val i = 0} :=
  isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const

private theorem closed_deleted (A : Cut g) : IsClosed (deleted .polygon A) := by
  suffices h : IsClosed (chart .polygon ⁻¹' deleted .polygon A) from
    isOpen_compl_iff.mp h.isOpen_compl
  cases A with
  | absolute => simp [deleted]
  | graph =>
    have he : chart .polygon ⁻¹' deleted .polygon (.graph : Cut g) =
        {x : Disk g | x.val none = 0} := by
      ext x
      change chart .polygon x ∈ Set.range (@Space.rim g .polygon) ↔ x.val none = 0
      unfold chart
      split
      · rename_i hx
        exact ⟨fun _ => hx,fun _ => ⟨_,rfl⟩⟩
      · rename_i hx
        refine ⟨?_,fun h => (hx h).elim⟩
        rintro ⟨_,h⟩
        cases h
    rw [he]
    exact coord_closed none
  | punctured p =>
    let J := {i : Node g // p.val.val i ≠ 0}
    have he : chart .polygon ⁻¹' deleted .polygon (.punctured p) =
        ⋃ i : J, {x : Disk g | x.val i.val = 0} := by
      ext x
      change chart .polygon x ∈ costar .polygon p ↔ _
      rw [Set.mem_iUnion]
      unfold chart
      split
      · rename_i hx
        exact ⟨fun _ => ⟨⟨none,p.property⟩,hx⟩,fun _ => trivial⟩
      · change (∃ i : Node g, p.val.val i ≠ 0 ∧ x.val i = 0) ↔
          ∃ i : J, x.val i.val = 0
        exact ⟨fun ⟨i,h,k⟩ => ⟨⟨i,h⟩,k⟩,fun ⟨i,k⟩ => ⟨i.val,i.property,k⟩⟩
    rw [he]
    exact isClosed_iUnion_of_finite fun i => coord_closed i.val

theorem removed_closed (A : Cut g) : IsClosed (removed F A) :=
  F.isClosedMap _ (closed_deleted A)

/-- The image of the costar retracts the punctured surface by a homotopy
that stays off the puncture and fixes the costar at every time. -/
def TargetPuncture (p : Inside g) : Prop :=
  F (.face p) ∉ removed F (.punctured p) ∧
  ∃ H : ContinuousMap ({z : S // z ≠ F (.face p)} × Time) S,
    (∀ z t, H (z,t) ≠ F (.face p)) ∧
    (∀ z, H (z,timeZero) = z.1) ∧
    (∀ z, H (z,timeOne) ∈ removed F (.punctured p)) ∧
    (∀ z, z.1 ∈ removed F (.punctured p) → ∀ t, H (z,t) = z.1)

theorem targetPuncture (p : Inside g) : TargetPuncture F p := by
  obtain ⟨hout,H,ha,h0,h1,hfix⟩ := puncture_model .polygon p
  let U := {z : S // z ≠ F (.face p)}
  let back : U → Punct .polygon p := fun z =>
    ⟨F.symm z.val,fun h => z.property ((F.apply_symm_apply z.val).symm.trans (congrArg F h))⟩
  have hb : Continuous back :=
    (F.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have eb (z : U) : F (back z).val = z.val := F.apply_symm_apply _
  let K : ContinuousMap (U × Time) S :=
    ⟨fun a => F (H (back a.1,a.2)),F.continuous.comp
      (H.continuous.comp ((hb.comp continuous_fst).prodMk continuous_snd))⟩
  refine ⟨fun h => hout ((removed_iff F _ _).mp h),K,?_,?_,?_,?_⟩
  · exact fun z t h => ha (back z) t (F.injective h)
  · exact fun z => (congrArg F (h0 (back z))).trans (eb z)
  · exact fun z => (removed_iff F (.punctured p) _).mpr (h1 (back z))
  · intro z hz t
    have h : (back z).val ∈ costar .polygon p := by
      apply (removed_iff F (.punctured p) _).mp
      rwa [eb]
    exact (congrArg F (hfix (back z) h t)).trans (eb z)

/-- The canonical inclusion of the image subcomplex into the complement. -/
def punctureInclusion (p : Inside g) :
    ContinuousMap (removed F (.punctured p)) {z : S // z ≠ F (.face p)} :=
  ⟨fun z => ⟨z.val,fun h => (targetPuncture F p).1 (h ▸ z.property)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The retraction splits the inclusion and the composite is homotopic
to the identity relative to the image of the deleted subcomplex. -/
theorem punctureDeformation (p : Inside g) :
    ∃ r : ContinuousMap {z : S // z ≠ F (.face p)} (removed F (.punctured p)),
      r.comp (punctureInclusion F p) = ContinuousMap.id _ ∧
      Nonempty ((ContinuousMap.id _).HomotopyRel ((punctureInclusion F p).comp r)
        {z | z.val ∈ removed F (.punctured p)}) := by
  obtain ⟨_,H,ha,h0,h1,hfix⟩ := targetPuncture F p
  let U := {z : S // z ≠ F (.face p)}
  let r : ContinuousMap U (removed F (.punctured p)) :=
    ⟨fun z => ⟨H (z,timeOne),h1 z⟩,
      (H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  refine ⟨r,?_,⟨?_⟩⟩
  · apply ContinuousMap.ext
    intro z
    exact Subtype.ext (hfix (punctureInclusion F p z) z.property timeOne)
  · exact {
      toFun := fun a => ⟨H (a.2,a.1),ha a.2 a.1⟩
      continuous_toFun := (H.continuous.comp continuous_swap).subtype_mk _
      map_zero_left := fun x => Subtype.ext (h0 x)
      map_one_left := fun _ => rfl
      prop' := fun t x hx => Subtype.ext (hfix x hx t) }

end ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
end
