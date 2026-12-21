import Mathlib.Topology.Homotopy.Lifting

/-! Lifting an embedded cell in the region of a covering. -/

namespace NonlinearBKNMorphism.Subexamples.MultiSection

/-- Each point above the chosen center specifies one embedded lift. Evaluation at
any other point of the cell gives a bijection onto the corresponding fiber. -/
theorem lift_open_cell {M S D : Type*} [TopologicalSpace M] [TopologicalSpace S]
    [TopologicalSpace D] [SimplyConnectedSpace D] [LocallyPathConnectedSpace D]
    {π : M → S} {R : Set S} (hp : Continuous π) (hc : IsCoveringMapOn π R)
    {f : D → S} (he : Topology.IsEmbedding f) (hr : ∀ z, f z ∈ R) (a : D) :
    ∃ q : (π ⁻¹' {f a}) → D → M, (∀ i, Topology.IsEmbedding (q i)) ∧
      (∀ i z, π (q i z) = f z) ∧ (∀ i, q i a = i.val) ∧
      ∀ z : D, ∀ x : M, π x = f z → ∃! i, q i z = x := by
  have lift (z : D) (x : M) (hx : π x = f z) :
      ∃! q : C(D, M), q z = x ∧ π ∘ q = f :=
    hc.existsUnique_continuousMap_lifts ⟨f, he.continuous⟩ (a₀ := z) hx hr
  choose q qa qπ using fun i : (π ⁻¹' {f a}) => (lift a i i.property).exists
  refine ⟨fun i => q i, ?_, fun i z => congrFun (qπ i) z, qa, ?_⟩
  · intro i
    apply Topology.IsEmbedding.of_comp (q i).continuous hp
    rwa [qπ i]
  · intro z x hx
    obtain ⟨g, ⟨hg, hgπ⟩, uniq⟩ := lift z x hx
    let i : (π ⁻¹' {f a}) := ⟨g a, congrFun hgπ a⟩
    have qi : q i = g := (lift a i i.property).unique ⟨qa i, qπ i⟩ ⟨rfl, hgπ⟩
    refine ⟨i, ?_, ?_⟩
    · change q i z = x
      rwa [qi]
    · intro j hj
      have qj : q j = g := uniq _ ⟨hj, qπ j⟩
      apply Subtype.ext
      exact (qa j).symm.trans (congrArg (fun k : C(D, M) => k a) qj)

end NonlinearBKNMorphism.Subexamples.MultiSection
