import NonlinearBKNMorphism.Geometry.Correspondence.ActionAverage
import NonlinearBKNMorphism.Geometry.Correspondence.ActionInverse

/-!
# Local holomorphic linearization at a compact group fixed point

After applying the inverse function theorem to the Haar average, shrink
the chart to the points whose entire orbit stays in its source. Compactness
makes this an open condition. The restricted chart identifies fixed points
with the fixed subspace of the tangent representation.
-/

namespace NonlinearBKNMorphism.ProjectiveMonodromy.LocalHolAction

open Set
open scoped ContDiff Topology

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Group K] [TopologicalSpace K] [CompactSpace K]
    {p : E} {U : Set E} (a : LocalHolAction K p U)

/-- A single open neighborhood on which all the group elements stay
in a prescribed local coordinate domain. -/
theorem invariant_open {V : Set E} (ho : IsOpen V) (hp : p ∈ V) (hs : V ⊆ U) :
    ∃ W : Set E, IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧ ∀ x ∈ W, ∀ k, a.act k x ∈ W := by
  let W := {x ∈ V | ∀ k, a.act k x ∈ V}
  have hw : IsOpen W := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    have h := a.cont.isOpen_inter_preimage (a.isOpen.prod isOpen_univ) ho
    obtain ⟨B, C, hB, _, hxB, hC, hBC⟩ :=
      generalized_tube_lemma (isCompact_singleton (x := x)) isCompact_univ h (by
        rintro ⟨y, k⟩ ⟨hy, _⟩
        have ey : y = x := hy
        subst y
        exact ⟨⟨hs hx.1, mem_univ k⟩, hx.2 k⟩)
    refine ⟨V ∩ B, ?_, ho.inter hB, hx.1, hxB rfl⟩
    intro y hy
    exact ⟨hy.1, fun k => (hBC (show (y, k) ∈ B ×ˢ C from ⟨hy.2, hC (mem_univ k)⟩)).2⟩
  refine ⟨W, hw, ⟨hp, fun k => by rw [a.fix]; exact hp⟩, fun _ hx => hx.1, ?_⟩
  intro x hx k
  refine ⟨hx.2 k, fun g => ?_⟩
  rw [a.mul g k x (hs hx.1)]
  exact hx.2 (g * k)

variable [IsTopologicalGroup K] [FiniteDimensional ℂ E]

/-- Bochner linearization on an invariant neighborhood, in the given
chart. The same neighborhood works for all elements of the compact group. -/
theorem linearize :
    ∃ e : OpenPartialHomeomorph E E, p ∈ e.source ∧ e.source ⊆ U ∧ e p = 0 ∧
      fderiv ℂ e p = ContinuousLinearMap.id ℂ E ∧
      ContDiffOn ℂ ∞ e e.source ∧ ContDiffOn ℂ ∞ e.symm e.target ∧
      (∀ x ∈ e.source, ∀ k, a.act k x ∈ e.source ∧
        e (a.act k x) = fderiv ℂ (a.act k) p (e x)) ∧
      ∀ x ∈ e.source, ∀ k, a.act k x = x ↔ fderiv ℂ (a.act k) p (e x) = e x := by
  obtain ⟨f, hf, hf0, hd, hcomm⟩ := a.exists_average
  obtain ⟨d, he, hp, hs, h₁, h₂⟩ := action_inverse a.isOpen a.mem hf hd
  rw [← he] at hf0 hd hcomm
  obtain ⟨W, ho, hpW, hW, hi⟩ := a.invariant_open d.open_source hp hs
  let e := d.restrOpen W ho
  have H (x : E) (hx : x ∈ e.source) (k : K) :
      a.act k x ∈ e.source ∧ e (a.act k x) = fderiv ℂ (a.act k) p (e x) := by
    have hm := hi x hx.2 k
    exact ⟨⟨hW hm, hm⟩, hcomm x (hs hx.1) k⟩
  refine ⟨e, ⟨hp, hpW⟩, fun _ hx => hs hx.1, hf0, hd,
    h₁.mono (fun _ hx => hx.1), h₂.mono (fun _ hy => hy.1), H, ?_⟩
  intro x hx k
  rw [← (H x hx k).2]
  exact ⟨congrArg e, fun h => e.injOn (H x hx k).1 hx h⟩

end NonlinearBKNMorphism.ProjectiveMonodromy.LocalHolAction
