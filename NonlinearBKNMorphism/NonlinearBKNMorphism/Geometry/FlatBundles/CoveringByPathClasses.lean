import NonlinearBKNMorphism.Geometry.FlatBundles.PathClassTopology

/-! Evenly covered neighborhoods of the path-class projection. -/

open Set Filter
open scoped Topology unitInterval
open Path.Homotopic

noncomputable section

namespace ComplexFiberBundle.Geometry.FlatBundles.PathCover

set_option maxHeartbeats 2400000

universe u

variable {S : Type u} [TopologicalSpace S] {o : S}

open Function

variable {U : Set S} {a b : Total o}

theorem Step.eq_of_same (h : Step U a b) (hu : IsSimplyConnected U)
    (e : a.point = b.point) : a = b := by
  obtain ⟨x,p⟩ := a
  obtain ⟨y,q⟩ := b
  change x = y at e
  subst y
  obtain ⟨γ,hγ,h⟩ := h
  obtain ⟨l,_⟩ :=
    (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hu).2 x γ hγ
  have he : Path.Homotopic.Quotient.mk γ = .refl x :=
    Path.Homotopic.Quotient.eq.mpr ⟨l⟩
  change p.trans (Path.Homotopic.Quotient.mk γ) = q at h
  rw [he,Path.Homotopic.Quotient.trans_refl] at h
  rw [h]

theorem sheetCovers (hu : IsSimplyConnected U) (ha : a.point ∈ U) :
    SurjOn Total.point {b | Step U a b} U := by
  intro y hy
  obtain ⟨γ,hγ⟩ := hu.isPathConnected.joinedIn a.point ha y hy
  exact ⟨⟨y,a.label.trans (.mk γ)⟩,⟨γ,hγ,rfl⟩,rfl⟩

variable [LocallyPathConnectedSpace S]

theorem sheetOpenIff (hu : IsSimplyConnected U) (hU : IsOpen U)
    (ha : a.point ∈ U) {W : Set S} (hw : W ⊆ U) :
    IsOpen W ↔ IsOpen (Total.point ⁻¹' W ∩ {b | Step U a b}) := by
  refine ⟨fun h => (h.preimage projectionContinuous).inter (openSheet hU a),?_⟩
  intro h
  have eq : Total.point '' (Total.point ⁻¹' W ∩ {b | Step U a b}) = W := by
    ext y
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact hb.1
    · intro hy
      obtain ⟨b,hb,rfl⟩ := sheetCovers hu ha (hw hy)
      exact ⟨b,⟨hy,hb⟩,rfl⟩
  exact eq ▸ projectionOpen _ h

/-- Each simply connected open set is evenly covered. Its sheets are
indexed by path classes to any one point in the set. -/
theorem evenly [PathConnectedSpace S] (o x : S) (hx : x ∈ U)
    (hU : IsOpen U) (hu : IsSimplyConnected U) :
    IsEvenlyCovered (Total.point : Total o → S) x (Total.point (o := o) ⁻¹' {x}) := by
  let D := Path.Homotopic.Quotient o x
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  let : Nonempty D := ⟨Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath o x)⟩
  let : Nonempty (S → Total o) := ⟨fun _ => ⟨o,.refl o⟩⟩
  let A (d : D) : Total o := ⟨x,d⟩
  let sheet (d : D) := {b | Step U (A d) b}
  have inj (d : D) : InjOn Total.point (sheet d) := by
    intro b hb c hc h
    exact (Step.thenStep (Step.rev hb) hc).eq_of_same hu h
  have dis : Pairwise (Disjoint on sheet) := by
    intro p q hpq
    apply disjoint_left.mpr
    intro b hp hq
    have eq : A p = A q := (Step.thenStep hp (Step.rev hq)).eq_of_same hu rfl
    exact hpq (eq_of_heq (Total.mk.inj eq).2)
  have ex : (Total.point : Total o → S) ⁻¹' U ⊆ ⋃ d, sheet d := by
    intro b hb
    obtain ⟨γ,hγ⟩ := hu.isPathConnected.joinedIn b.point hb x hx
    exact mem_iUnion.mpr ⟨b.label.trans (.mk γ),Step.rev ⟨γ,hγ,rfl⟩⟩
  let τ := IsOpen.trivializationDiscrete (f := (Total.point : Total o → S))
    sheet U hU (fun d _ h => sheetOpenIff (a := A d) hu hU hx h)
    inj (fun d => sheetCovers (a := A d) hu hx) dis ex
  exact (IsEvenlyCovered.of_trivialization (t := τ) (x := x) hx).to_isEvenlyCovered_preimage

theorem covering [PathConnectedSpace S] (o : S)
    (localSC : ∀ x : S, ∃ U : Set S, x ∈ U ∧ IsOpen U ∧ SimplyConnectedSpace U) :
    IsCoveringMap (Total.point : Total o → S) := by
  intro x
  obtain ⟨U,hx,hU,hu⟩ := localSC x
  exact evenly o x hx hU hu

end ComplexFiberBundle.Geometry.FlatBundles.PathCover

end
