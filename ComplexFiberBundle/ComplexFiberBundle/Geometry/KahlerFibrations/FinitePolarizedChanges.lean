import ComplexFiberBundle.Geometry.KahlerFibrations.RestrictChernMetric

noncomputable section
open Filter Set Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
namespace Component

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
    {ι : Type u} {L : LineAtlas n Y ι} {Ω η : Forms n Y} {U : TopologicalSpace.Opens Y}

/-- A liftable automorphism in the identity component that has the required
pullback on the indicated region and fixes its complement. -/
def Change (L : LineAtlas n Y ι) (Ω η : Forms n Y) (s : Set Y) : Prop :=
  letI := actionTopology (evalGroup (polarizedGroup L))
  ∃ g : polarizedGroup L, g ∈ connectedComponent (1 : polarizedGroup L) ∧
    (∀ y ∉ s, g.val.e y = y) ∧
    ∀ (c : Patch n Y) (x : Coord n), x ∈ c.dom → c.param x ∈ s →
      Ω (move g.val c) x = η c x

variable [CompactSpace Y] [T2Space Y]

omit [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] in
theorem Change.union (ho : Kahler Ω) {s t : Set Y} (hs : IsOpen s) (ht : IsOpen t)
    (hd : Disjoint s t) (a : Change L Ω η s) (b : Change L Ω η t) :
    Change L Ω η (s ∪ t) := by
  let := actionTopology (evalGroup (polarizedGroup L))
  let : IsTopologicalGroup (polarizedGroup L) := action_topologicalGroup _
  obtain ⟨g,hg,hgs,hgΩ⟩ := a
  obtain ⟨k,hk,hkt,hkΩ⟩ := b
  refine ⟨g*k,mul_mem_connectedComponent_one hg hk,?_,?_⟩
  · intro y hy
    change g.val.e (k.val.e y) = y
    rw [hkt y (fun h => hy (Or.inr h)),hgs y (fun h => hy (Or.inl h))]
  · intro c x hx hx'
    rcases hx' with h | h
    · refine (germ ho (c := move (g*k).val c) (d := move g.val c) hx hx ?_).trans
        (hgΩ c x hx h)
      filter_upwards [(c.hol x hx).continuousAt.preimage_mem_nhds (hs.mem_nhds h)] with z hz
      exact congrArg g.val.e (hkt _ (Set.disjoint_left.mp hd hz))
    · refine (germ ho (c := move (g*k).val c) (d := move k.val c) hx hx ?_).trans
        (hkΩ c x hx h)
      filter_upwards [(c.hol x hx).continuousAt.preimage_mem_nhds (ht.mem_nhds h)] with z hz
      have hp : k.val.e (c.param z) ∈ t := by
        by_contra hn
        have he := k.val.e.injective (hkt _ hn)
        exact hn (he.symm ▸ (show c.param z ∈ t from hz))
      exact hgs _ (fun he => Set.disjoint_left.mp hd he hp)

omit [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] in
theorem finite_change (ho : Kahler Ω) (h : ∀ y : Y, Change L Ω η (connectedComponent y))
    (s : Finset Y) : Change L Ω η (⋃ y ∈ s, connectedComponent y) := by
  classical
  let := actionTopology (evalGroup (polarizedGroup L))
  let : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace (Coord n) Y
  induction s using Finset.induction_on with
  | empty =>
    rw [Set.biUnion_empty_finset]
    exact ⟨1,mem_connectedComponent,fun _ _ => rfl,fun _ _ _ h => h.elim⟩
  | @insert x s _ ih =>
    rw [Finset.set_biUnion_insert]
    let S := ⋃ y ∈ s, connectedComponent y
    by_cases hx : x ∈ S
    · have hs : connectedComponent x ⊆ S := by
        obtain ⟨y,hy⟩ := mem_iUnion.mp hx
        obtain ⟨hy',hy⟩ := mem_iUnion.mp hy
        rw [← connectedComponent_eq hy]
        exact subset_iUnion₂_of_subset y hy' Subset.rfl
      rw [union_eq_self_of_subset_left hs]
      exact ih
    · have hd : Disjoint (connectedComponent x) S := by
        refine Set.disjoint_left.mpr ?_
        intro z hz hz'
        obtain ⟨y,hy⟩ := mem_iUnion.mp hz'
        obtain ⟨hy',hy⟩ := mem_iUnion.mp hy
        apply hx
        exact mem_iUnion₂.mpr ⟨y,hy',connectedComponent_eq_iff_mem.mp
          ((connectedComponent_eq hz).trans (connectedComponent_eq hy).symm)⟩
      exact Change.union ho isOpen_connectedComponent
        (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_connectedComponent) hd (h x) ih

omit [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] in
/-- Compactness reduces the assembly to a finite cover by components.
Different choices of centers for the same component do not cause repetitions. -/
theorem assemble (ho : Kahler Ω) (he : Kahler η)
    (h : ∀ y : Y, Change L Ω η (connectedComponent y)) :
    letI := actionTopology (evalGroup (polarizedGroup L))
    ∃ g : polarizedGroup L, g ∈ connectedComponent (1 : polarizedGroup L) ∧
      pull g.val Ω = η := by
  let : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace (Coord n) Y
  let := actionTopology (evalGroup (polarizedGroup L))
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (connectedComponent : Y → Set Y)
    (fun _ => isOpen_connectedComponent) (fun y _ => mem_iUnion.mpr ⟨y,mem_connectedComponent⟩)
  obtain ⟨g,hg,_,h'⟩ := finite_change ho h s
  refine ⟨g,hg,?_⟩
  funext c x
  by_cases hx : x ∈ c.dom
  · exact h' c x hx (hs (mem_univ _))
  · exact ((ho.1 (move g.val c)).2.1 x hx).trans ((he.1 c).2.1 x hx).symm

end Component
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
