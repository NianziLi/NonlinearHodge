import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Gluing local inverses along a compact fiber

A map to the product with a compact manifold which is a local
diffeomorphism along one fiber, and bijective there, trivializes
a proper projection on a single neighborhood of the base point.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.ProperBundle

open Filter Set Topology
open scoped Manifold ContDiff

variable {T S Y : Type*} [TopologicalSpace T] [TopologicalSpace S]
  [TopologicalSpace Y] [T2Space S] [T2Space Y] [CompactSpace Y]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace E T] [ChartedSpace F (S × Y)]
  {I : ModelWithCorners ℝ E E} {J : ModelWithCorners ℝ F F}

theorem glue [Nonempty T] {f : T → S} (hp : IsProperMap f) (s : S)
    (H : T → S × Y) (hH : ∀ x, (H x).1 = f x)
    (hi : InjOn H (f ⁻¹' {s})) (hs : ∀ y, ∃ x, f x = s ∧ H x = (s,y))
    (hl : ∀ x, f x = s → IsLocalDiffeomorphAt I J ∞ H x) :
    ∃ (U : Set S) (e : OpenPartialHomeomorph T (S × Y)),
      IsOpen U ∧ s ∈ U ∧ e.source = f ⁻¹' U ∧ e.target = U ×ˢ univ ∧
      (∀ x ∈ e.source, e x = H x) ∧ ContMDiffOn I J ∞ e e.source ∧
      ContMDiffOn J I ∞ e.symm e.target := by
  classical
  have hk := hp.isCompact_preimage (isCompact_singleton (x := s))
  obtain ⟨V,ho,hV,hj⟩ := hi.exists_isOpen_superset hk
    (fun x hx => (hl x hx).contMDiffAt.continuousAt) (by
      intro x hx
      obtain ⟨e,he,heq⟩ := hl x hx
      refine ⟨e.source,e.open_source.mem_nhds he,?_⟩
      intro a ha b hb hab
      exact e.toPartialEquiv.injOn ha hb ((heq ha).symm.trans (hab.trans (heq hb))))
  let D := V ∩ {x | IsLocalDiffeomorphAt I J ∞ H x}
  have hD : IsOpen D := by
    refine ho.inter (isOpen_iff_mem_nhds.mpr ?_)
    intro x hx
    obtain ⟨e,he,heq⟩ := hx
    filter_upwards [e.open_source.eventually_mem he] with y hy using ⟨e,hy,heq⟩
  have hK : f ⁻¹' {s} ⊆ D := fun x hx => ⟨hV hx,hl x hx⟩
  let O := (f '' Dᶜ)ᶜ
  have hO : IsOpen O := (hp.isClosedMap _ hD.isClosed_compl).isOpen_compl
  have hsO : s ∈ O := by
    rintro ⟨x,hx,hfx⟩
    exact hx (hK hfx)
  have hOD : f ⁻¹' O ⊆ D := by
    intro x hx
    exact of_not_not fun hn => hx ⟨x,hn,rfl⟩
  have hcover : ({s} : Set S) ×ˢ (univ : Set Y) ⊆ interior (H '' D) := by
    rintro ⟨t,y⟩ ⟨ht,_⟩
    obtain rfl : t = s := ht
    obtain ⟨x,hx,he⟩ := hs y
    have h := hl x hx
    have hn : D ∈ 𝓝 (h.localInverse (H x)) := by
      rw [h.localInverse_left_inv h.localInverse_mem_target]
      exact hD.mem_nhds (hK hx)
    rw [← he,mem_interior_iff_mem_nhds]
    filter_upwards [h.continuousAt_localInverse.eventually hn,h.localInverse_eventuallyEq_right]
      with z hz hz' using ⟨h.localInverse z,hz,hz'⟩
  obtain ⟨A,B,hA,_,ha,hb,hab⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    isOpen_interior hcover
  let U := O ∩ A
  have hU : IsOpen U := hO.inter hA
  let R := f ⁻¹' U
  have hR : IsOpen R := hU.preimage hp.continuous
  have hRD : R ⊆ D := fun _ hx => hOD hx.1
  have hsm (x : T) (hx : x ∈ R) : IsLocalDiffeomorphAt I J ∞ H x := (hRD hx).2
  have hto : MapsTo H R (U ×ˢ univ) := by
    intro x hx
    exact ⟨(hH x).symm ▸ (show f x ∈ U from hx),mem_univ _⟩
  have hon : SurjOn H R (U ×ˢ univ) := by
    intro y hy
    obtain ⟨x,_,hx⟩ := interior_subset (hab (show y ∈ A ×ˢ B from ⟨hy.1.2,hb hy.2⟩))
    exact ⟨x,by change f x ∈ U; rw [← hH x,hx]; exact hy.1,hx⟩
  let r := Function.invFunOn H R
  have hleft : LeftInvOn r H R := (hj.mono (hRD.trans inter_subset_left)).leftInvOn_invFunOn
  have hf : ContMDiffOn I J ∞ H R :=
    fun x hx => (hsm x hx).contMDiffAt.contMDiffWithinAt
  have hr : ContMDiffOn J I ∞ r (U ×ˢ univ) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hon hy
    have h := hsm x hx
    have hn : R ∈ 𝓝 (h.localInverse (H x)) := by
      rw [h.localInverse_left_inv h.localInverse_mem_target]
      exact hR.mem_nhds hx
    apply ContMDiffAt.contMDiffWithinAt
    apply h.contMDiffAt_localInverse.congr_of_eventuallyEq
    filter_upwards [h.continuousAt_localInverse.eventually hn,h.localInverse_eventuallyEq_right]
      with z hz hz'
    exact (congrArg r (show H (h.localInverse z) = z from hz').symm).trans (hleft hz)
  let e : OpenPartialHomeomorph T (S × Y) :=
    { toFun := H
      invFun := r
      source := R
      target := U ×ˢ univ
      map_source' := hto
      map_target' := fun _ hy => Function.invFunOn_mem (hon hy)
      left_inv' := hleft
      right_inv' := fun _ hy => Function.invFunOn_eq (hon hy)
      open_source := hR
      open_target := hU.prod isOpen_univ
      continuousOn_toFun := hf.continuousOn
      continuousOn_invFun := hr.continuousOn }
  exact ⟨U,e,hU,⟨hsO,ha rfl⟩,rfl,rfl,fun _ _ => rfl,hf,hr⟩

end NonlinearBKNMorphism.Subfibrations.ProperBundle

