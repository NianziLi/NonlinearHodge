import NonlinearBKNMorphism.Cohomology.Sections.SmoothPatch

/-!
# Relative smoothing of manifold-valued maps on a compact set

Finitely many plateaux of smooth bumps cover the set where smoothness
is needed. A common open constraint on the graph retains all the chosen
target charts at every stage. The corrections avoid the prescribed closed
set and preserve all the smooth points of the original map.
-/

noncomputable section

open Filter Set Metric Function
open scoped Topology ContDiff Manifold

namespace NonlinearBKNMorphism.Bochner

variable {E H M F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

/-- Smooth a continuous manifold-valued map on a compact set while
fixing a disjoint closed set. -/
theorem relative_smoothing {f : M → N} (hf : Continuous f) {A D : Set M}
    (hA : IsCompact A) (hD : IsClosed D) (had : Disjoint A D) :
    ∃ g : M → N, Continuous g ∧ EqOn g f D ∧ ∀ x,
      x ∈ A ∨ ContMDiffAt I 𝓘(ℝ,F) ∞ f x → ContMDiffAt I 𝓘(ℝ,F) ∞ g x := by
  classical
  let U (i : A) := (chartAt F (f i)).source
  have hex (i : A) : ∃ χ : SmoothBumpFunction I (i : M),
      tsupport χ ⊆ Dᶜ ∩ f ⁻¹' U i := by
    have hu : Dᶜ ∩ f ⁻¹' U i ∈ 𝓝 (i : M) :=
      inter_mem (hD.isOpen_compl.mem_nhds (Set.disjoint_left.mp had i.property))
        (hf.continuousAt.preimage_mem_nhds
          ((chartAt F (f i)).open_source.mem_nhds (mem_chart_source _ _)))
    obtain ⟨χ,_,hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (i : M)).mem_iff.mp hu
    exact ⟨χ,hχ⟩
  choose χ hχ using hex
  let W (i : A) := interior {x | χ i x = 1}
  have hw : A ⊆ ⋃ i, W i := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact (χ ⟨x,hx⟩).eventuallyEq_one
  obtain ⟨s,hs⟩ := hA.elim_finite_subcover W (fun _ => isOpen_interior) hw
  let R : Set (M × N) := ⋂ i ∈ s,
    ((tsupport (χ i))ᶜ ×ˢ univ ∪ univ ×ˢ U i)
  have ho : IsOpen R := isOpen_biInter_finset fun i _ =>
    (((isClosed_tsupport _).isOpen_compl).prod isOpen_univ).union
      (isOpen_univ.prod (chartAt F (f i)).open_source)
  have hR (x : M) : (x,f x) ∈ R := by
    refine mem_iInter₂.mpr fun i _ => ?_
    by_cases hx : x ∈ tsupport (χ i)
    · exact Or.inr ⟨trivial,(hχ i hx).2⟩
    · exact Or.inl ⟨hx,trivial⟩
  have smooth (t : Finset A) (ht : t ⊆ s) :
      ∃ g : M → N, Continuous g ∧ EqOn g f D ∧ (∀ x, (x,g x) ∈ R) ∧ ∀ x,
        x ∈ (⋃ i ∈ t, W i) ∨ ContMDiffAt I 𝓘(ℝ,F) ∞ f x → ContMDiffAt I 𝓘(ℝ,F) ∞ g x := by
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨f,hf,fun _ _ => rfl,hR,fun x hx => by simpa using hx⟩
    | @insert i t _ ih =>
      obtain ⟨g,hg,hgD,hgR,hg'⟩ := ih (Finset.subset_insert _ _ |>.trans ht)
      have hi := ht (Finset.mem_insert_self i t)
      have hu : ∀ x ∈ tsupport (χ i), g x ∈ U i := by
        intro x hx
        rcases mem_iInter₂.mp (hgR x) i hi with hn|hy
        · exact (hn.1 hx).elim
        · exact hy.2
      obtain ⟨G,hG,hGg,hGR,hG'⟩ :=
        Smoothing.smooth_patch I hg (χ i) (f i) hu ho hgR
      refine ⟨G,hG,?_,hGR,?_⟩
      · intro x hx
        have hn : x ∉ tsupport (χ i) := fun h => (hχ i h).1 hx
        exact (hGg hn).trans (hgD hx)
      · intro x h
        apply hG' x
        rcases h with h|h
        · obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp h
          rcases Finset.mem_insert.mp hj with rfl|hj
          · exact Or.inl (mem_interior_iff_mem_nhds.mp hx)
          · exact Or.inr (hg' x (Or.inl (mem_iUnion₂.mpr ⟨j,hj,hx⟩)))
        · exact Or.inr (hg' x (Or.inr h))
  obtain ⟨g,hg,hgD,_,hg'⟩ := smooth s (Finset.Subset.refl _)
  exact ⟨g,hg,hgD,fun x hx => hg' x (hx.imp_left fun h => hs h)⟩

end NonlinearBKNMorphism.Bochner
