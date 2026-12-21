import NonlinearBKNMorphism.Analysis.ComplexAnalysis.BarTransition

/-!
# Local solution frames over an open set

The neighborhoods are indexed by their centers. Every frame takes
the identity value at its own center. On pairwise overlaps the changes
are invertible and holomorphic and on triple overlaps they compose.
-/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault

open Filter Set
open scoped Matrix.Norms.Elementwise ContDiff ComplexConjugate Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {x : E}

variable [NormedSpace ℂ E]
    {A : E → E → Square n} {U : E → Square n}

variable {S T : Set E}

theorem FrameOn.restrict (h : FrameOn A U S) (ho : IsOpen T) (ht : T ⊆ S) : FrameOn A U T :=
  ⟨ho,h.smooth.mono ht,fun y hy => h.unit y (ht hy),fun y hy => h.equation y (ht hy)⟩

variable [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]

theorem OneVariableSolution.frame_near (solve : OneVariableSolution E (Square n))
    (ho : IsOpen S) (ha : ∀ y ∈ S, FlatAt A y) (hx : x ∈ S) :
    ∃ (V : Set E) (U : E → Square n), V ⊆ S ∧ x ∈ V ∧ U x = 1 ∧ FrameOn A U V := by
  have h : ∀ᶠ y in 𝓝 x, FlatAt A y :=
    (ho.eventually_mem hx).mono fun y hy => ha y hy
  obtain ⟨U,V,hU,hx',hV⟩ := solve.frame_iff.mp h
  exact ⟨V ∩ S,U,inter_subset_right,⟨hx',hx⟩,hU,
    hV.restrict (hV.isOpen.inter ho) inter_subset_left⟩

theorem OneVariableSolution.frame_atlas (solve : OneVariableSolution E (Square n))
    (ho : IsOpen S) (ha : ∀ y ∈ S, FlatAt A y) :
    ∃ (V : S → Set E) (U : S → E → Square n),
      (∀ p : S, V p ⊆ S ∧ p.val ∈ V p ∧ U p p.val = 1 ∧ FrameOn A (U p) (V p)) ∧
      (∀ p q : S, DifferentiableOn ℂ (frameChange (U p) (U q)) (V p ∩ V q)) ∧
      (∀ p q : S, ∀ y ∈ V p ∩ V q, IsUnit (frameChange (U p) (U q) y)) ∧
      (∀ p : S, ∀ y ∈ V p, frameChange (U p) (U p) y = 1) ∧
      (∀ p q r : S, ∀ y ∈ V p ∩ V q ∩ V r,
        frameChange (U p) (U q) y * frameChange (U q) (U r) y = frameChange (U p) (U r) y) := by
  choose V U h using fun p : S => solve.frame_near ho ha p.property
  have hu (p : S) : FrameOn A (U p) (V p) := (h p).2.2.2
  exact ⟨V,U,h,fun p q => (hu p).transition_holomorphic (hu q),
    fun p q _ hy => frameChange_unit ((hu p).unit _ hy.1) ((hu q).unit _ hy.2),
    fun p _ hy => frameChange_self ((hu p).unit _ hy),
    fun p q r _ hy => frameChange_cocycle (U p) ((hu q).unit _ hy.1.2) (U r)⟩

end NonlinearBKNMorphism.Dolbeault
