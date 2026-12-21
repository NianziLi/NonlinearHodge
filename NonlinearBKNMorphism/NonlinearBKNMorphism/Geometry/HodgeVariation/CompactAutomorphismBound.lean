import NonlinearBKNMorphism.Geometry.HodgeVariation.NearbyHomotopyOfCurveMaps
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.FiniteCentralGroup
open MarkedSeparation MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] [ChartedSpace ℂ X]
  [T2Space S] [CompactSpace S] [T2Space X] [CompactSpace X] {g : ℕ}

def asMap (m : S ≃ₜ X) (f : X ≃ₜ X) : C(S,X) :=
  ⟨fun s => f (m s), f.continuous.comp m.continuous⟩

/-- Rigid maps lying in any compact family of continuous maps form
a finite set. No compactness assumption on the holomorphic locus is needed. -/
theorem compact_bound (hx : ComplexAtlas X) (hg : HasGenus S g) (h2 : 2 ≤ g)
    (m : S ≃ₜ X) {K : Set C(S,X)} (hk : IsCompact K) :
    {f : X ≃ₜ X | HolomorphicMap f ∧ HolomorphicMap f.symm ∧ asMap m f ∈ K}.Finite := by
  let p := fun U : Set C(S,X) =>
    {f : X ≃ₜ X | HolomorphicMap f ∧ HolomorphicMap f.symm ∧ asMap m f ∈ U}.Finite
  refine hk.induction_on (p := p) ?_ ?_ ?_ ?_
  · exact Set.Subsingleton.finite (fun _ h => False.elim h.2.2)
  · intro U V huv hv
    exact Set.Finite.subset hv (fun _ h => ⟨h.1,h.2.1,huv h.2.2⟩)
  · intro U V hu hv
    apply Set.Finite.subset (Set.Finite.union hu hv)
    rintro f ⟨hf,hi,h⟩
    exact h.elim (fun k => Or.inl ⟨hf,hi,k⟩) (fun k => Or.inr ⟨hf,hi,k⟩)
  · intro f _
    refine ⟨{k | k.Homotopic f},mem_nhdsWithin_of_mem_nhds (homotopic_near f),
      Set.Subsingleton.finite ?_⟩
    rintro h ⟨hh,_,hh'⟩ k ⟨_,hk,hk'⟩
    have ht : (asMap m h).Homotopic (asMap m k) :=
      (show (asMap m h).Homotopic f from hh').trans
        (show (asMap m k).Homotopic f from hk').symm
    exact markedRigidityOfSurfaceGenus hx hg h2 m (m.trans k) h k hh hk ht
      (ContinuousMap.Homotopic.refl _)

/- All comparisons preserving a continuous separating function are
contained in one compact subset of the compact-open map space. -/
omit [ChartedSpace ℂ X] [T2Space X] [CompactSpace X] [T2Space S] in
theorem compact_envelope (m : S ≃ₜ X) (P : Gauge Unit S) :
    ∃ K : Set C(S,X), IsCompact K ∧
      ∀ f : X ≃ₜ X, (∀ s t, P.d () (m.symm (f (m s))) (m.symm (f (m t))) = P.d () s t) →
        asMap m f ∈ K := by
  let A := ↥(comparisons P P)
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp (comparisons_closed P P).isCompact
  let H : C(A × S,X) := ⟨fun z => m (comparison P P z.1 z.2),
    m.continuous.comp (evaluation P P)⟩
  refine ⟨range H.curry,isCompact_range H.curry.continuous,?_⟩
  intro f h
  let k := (m.trans f).trans m.symm
  have he : (((),()),(k : S → S),(k.symm : S → S)) ∈ comparisons P P := by
    intro s t
    have hz : P.d () (k s) (k (k.symm t)) = P.d () s (k.symm t) := h s _
    rw [Homeomorph.apply_symm_apply] at hz
    exact hz
  refine ⟨⟨_,he⟩,ContinuousMap.ext fun s => ?_⟩
  exact m.apply_symm_apply _

theorem finite_automorphisms (hx : ComplexAtlas X) (hg : HasGenus S g) (h2 : 2 ≤ g)
    (m : S ≃ₜ X) (P : Gauge Unit S)
    (inv : ∀ f : X ≃ₜ X, HolomorphicMap f → HolomorphicMap f.symm →
      ∀ s t, P.d () (m.symm (f (m s))) (m.symm (f (m t))) = P.d () s t) :
    {f : X ≃ₜ X | HolomorphicMap f ∧ HolomorphicMap f.symm}.Finite := by
  obtain ⟨K,hK,he⟩ := compact_envelope m P
  exact (compact_bound hx hg h2 m hK).subset
    (fun f h => ⟨h.1,h.2,he f (inv f h.1 h.2)⟩)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.FiniteCentralGroup
end
