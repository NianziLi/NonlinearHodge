import NonlinearBKNMorphism.Geometry.Subfibrations.FiniteCoordinates
import NonlinearBKNMorphism.Examples.Subfibrations.FiniteCurveMap
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Local semi-finiteness without a bound on the number of sheets

Remark 5.2(ii). In the ramified case one needs only properness of
the analytic covering on each component and discreteness of the
zero-dimensional fibers. In the unramified case a local product
description gives a homeomorphism on each component after shrinking
the base neighborhood to a connected one.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold
namespace NonlinearBKNMorphism.Subfibrations

variable {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]
  {p : T → S} {U V : Set S}

/-- Compactness of a fiber in one sheet, combined with discreteness
in the original total space, gives finiteness in this sheet. -/
theorem finiteOnSheet_of_proper_discrete (c : Sheets p U)
    (hproper : IsProperMap (sheetProjection c)) (hd : ∀ s, IsDiscrete (p ⁻¹' {s})) :
    FiniteOnSheet c := by
  refine ⟨hproper, fun s => (hproper.isCompact_preimage isCompact_singleton).finite ?_⟩
  have h : IsDiscrete ((Subtype.val : ↥c.val → T) ⁻¹' (p ⁻¹' {s.val})) :=
    (hd s.val).preimage continuous_subtype_val.continuousOn Subtype.val_injective
  exact h.mono fun y hy => congrArg Subtype.val (show sheetProjection c y = s from hy)

/-- In particular, it suffices that each component map be an analytic
covering. We use only its properness and the discrete fibers in (a). -/
theorem locallySemiFinite_of_sheetwise_proper (hd : ∀ s, IsDiscrete (p ⁻¹' {s}))
    (hp : ∀ s : S, ∃ U : Set S, IsOpen U ∧ s ∈ U ∧
      ∀ c : Sheets p U, IsProperMap (sheetProjection c)) :
    LocallySemiFinite p := by
  intro s
  obtain ⟨W,ho,hs,hw⟩ := hp s
  exact ⟨W,ho,hs,fun c => finiteOnSheet_of_proper_discrete c (hw c) hd⟩

/-- For connected Riemann surfaces, discreteness follows from
holomorphicity and nonconstancy, even at ramification points. -/
theorem locallySemiFinite_of_curve [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ,ℂ) 1 T]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S] [T2Space S] [ConnectedSpace T]
    (hol : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) p) (hne : ∃ x y, p x ≠ p y)
    (hp : ∀ s : S, ∃ U : Set S, IsOpen U ∧ s ∈ U ∧
      ∀ c : Sheets p U, IsProperMap (sheetProjection c)) :
    LocallySemiFinite p :=
  locallySemiFinite_of_sheetwise_proper
    (Subexamples.MultiSection.curve_map_open_discrete hol hne).2 hp

/-- Inside a covering trivialization, the sheet label is constant on
each component. Conversely, varying just the base point over a connected
set with the label fixed stays inside the same component. -/
theorem homeomorph_on_sheet {I : Type*} [TopologicalSpace I] [DiscreteTopology I]
    (H : (p ⁻¹' U) ≃ₜ U × I) (hH : ∀ z, (H z).1.val = p z.val)
    (hv : V ⊆ U) (hconn : IsPreconnected V) (c : Sheets p V) :
    IsHomeomorph (sheetProjection c) := by
  obtain ⟨x,hx,he⟩ := c.property
  have hx' : x ∈ c.val := he.symm ▸ mem_connectedComponentIn hx
  let x₀ : ↥c.val := ⟨x,hx'⟩
  let ι : ↥c.val → (p ⁻¹' U) := fun y => ⟨y.val, hv (sheet_subset c y.property)⟩
  let ρ : V → U := fun y => ⟨y.val, hv y.property⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  have hρ : Continuous ρ := continuous_subtype_val.subtype_mk _
  have hfst (z : ↥c.val) : (H (ι z)).1 = ρ (sheetProjection c z) :=
    Subtype.ext (hH (ι z))
  have : PreconnectedSpace ↥c.val := isPreconnected_iff_preconnectedSpace.mp
    (he.symm ▸ isPreconnected_connectedComponentIn)
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hconn
  let k := (H (ι x₀)).2
  have hsnd (z : ↥c.val) : (H (ι z)).2 = k :=
    (H.continuous.comp hι).snd.isConst_of_preconnectedSpace z x₀
  let lift : V → T := fun s => (H.symm (ρ s,k)).val
  have hl : Continuous lift :=
    continuous_subtype_val.comp (H.symm.continuous.comp (hρ.prodMk continuous_const))
  have hr (s : V) : p (lift s) = s.val := by
    dsimp only [lift]
    rw [← hH, H.apply_symm_apply]
  have hleft (z : ↥c.val) : lift (sheetProjection c z) = z.val := by
    have hm : (ρ (sheetProjection c z), k) = H (ι z) :=
      Prod.ext (hfst z).symm (hsnd z).symm
    dsimp only [lift]
    rw [hm, H.symm_apply_apply]
  have hmaps : range lift ⊆ c.val := by
    rw [he]
    refine (isPreconnected_range hl).subset_connectedComponentIn
      ⟨sheetProjection c x₀, hleft x₀⟩ ?_
    rintro _ ⟨s,rfl⟩
    exact show p (lift s) ∈ V from (hr s).symm ▸ s.property
  have hs : Continuous (sheetProjection c) := by
    have hh : Continuous (fun y : ↥c.val => (H (ι y)).1.val) :=
      continuous_subtype_val.comp (H.continuous.comp hι).fst
    have hfun : (fun y : ↥c.val => (H (ι y)).1.val) = fun y => p y.val :=
      funext fun y => hH (ι y)
    rw [hfun] at hh
    exact hh.subtype_mk _
  let e : ↥c.val ≃ₜ V := {
    toFun := sheetProjection c
    invFun := fun s => ⟨lift s,hmaps (mem_range_self s)⟩
    left_inv := fun z => Subtype.ext (hleft z)
    right_inv := fun s => Subtype.ext (hr s)
    continuous_toFun := hs
    continuous_invFun := hl.subtype_mk _ }
  exact e.isHomeomorph

/-- There is no finiteness assumption on the fiber of this covering. -/
theorem homeomorph_sheets_of_covering [LocallyConnectedSpace S] (hp : IsCoveringMap p)
    (s : S) : ∃ V : Set S, IsOpen V ∧ s ∈ V ∧ IsConnected V ∧
      ∀ c : Sheets p V, IsHomeomorph (sheetProjection c) := by
  obtain ⟨hd,W,hs,ho,_,H,hH⟩ := hp s
  obtain ⟨V,hv,hvo,hvs,hvc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance s W (ho.mem_nhds hs)
  exact ⟨V,hvo,hvs,hvc,homeomorph_on_sheet H hH hv hvc.2⟩

theorem locallySemiFinite_of_covering [LocallyConnectedSpace S] (hp : IsCoveringMap p) :
    LocallySemiFinite p := by
  intro s
  obtain ⟨W,ho,hs,_,hw⟩ := homeomorph_sheets_of_covering hp s
  exact ⟨W,ho,hs,fun c => ⟨(hw c).isProperMap,fun z =>
    (finite_singleton z).preimage (hw c).injective.injOn⟩⟩

/-- The actual connected components are indexed by the fiber over any
point of the neighborhood. This does not require a choice of deck group. -/
def fiberEquivSheets {s : S} (hs : s ∈ U)
    (h : ∀ c : Sheets p U, IsHomeomorph (sheetProjection c)) :
    ↥(p ⁻¹' {s}) ≃ Sheets p U := by
  have hx (z : p ⁻¹' {s}) : z.val ∈ p ⁻¹' U :=
    show p z.val ∈ U from (show p z.val = s from z.property).symm ▸ hs
  let f (z : p ⁻¹' {s}) : Sheets p U :=
    ⟨connectedComponentIn (p ⁻¹' U) z.val,z.val,hx z,rfl⟩
  have mem (z : p ⁻¹' {s}) : z.val ∈ (f z).val := mem_connectedComponentIn (hx z)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro z w hw
    have hw' : w.val ∈ (f z).val := hw.symm ▸ mem w
    have eq : sheetProjection (f z) ⟨z.val,mem z⟩ = sheetProjection (f z) ⟨w.val,hw'⟩ :=
      Subtype.ext ((show p z.val = s from z.property).trans
        (show p w.val = s from w.property).symm)
    exact Subtype.ext (congrArg (Subtype.val : ↥(f z).val → T) ((h (f z)).injective eq))
  · intro c
    obtain ⟨y,hy⟩ := (h c).surjective ⟨s,hs⟩
    let z : p ⁻¹' {s} := ⟨y.val,congrArg Subtype.val hy⟩
    exact ⟨z,sheet_unique (mem z) y.property⟩

end NonlinearBKNMorphism.Subfibrations
