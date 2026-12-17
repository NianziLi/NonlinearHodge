import ComplexFiberBundle.Geometry.HodgeVariation.VerticalJets
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff Classical
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
set_option maxHeartbeats 2400000

variable {T : Parameter} {G E ι κ η : Type*} {Z : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {X V : T.Pts → Type*} [∀ t, TopologicalSpace (X t)] [∀ t, TopologicalSpace (V t)]
    {A : ∀ t, Atlas (V t) E (X t) G ι}
    {c : ∀ t, κ → OpenPartialHomeomorph (X t) ℂ}
    {H : Charts G Z η} {u : T.Pts → FixedTensor ι E Z}
    {F : Frames T V κ Z}

/-- Banach-valued representatives of all curve derivatives in a fixed
closed coordinate disc, over the original reduced parameter. -/
def DiscJets (f : Loc T → Z) (p : Loc T) (W : Set (Loc T)) : Prop :=
  ∃ r : ℝ, 0 < r ∧
    (∀ᶠ y in 𝓝 p.2, ∀ w : ↥(closedBall p.1 r), (w.val,y) ∈ W) ∧
    let _ : CompactSpace ↥(closedBall p.1 r) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    ∀ k : ℕ, ∃ a : T.Pts → C(↥(closedBall p.1 r),Z), ParamAt T a p.2 ∧
      ∀ᶠ y in 𝓝 p.2, ∀ w : ↥(closedBall p.1 r), a y w = curveJet f k (w.val,y)

/-- Use the genuine frames of a representing family. The disc lies in
the selected frame domain. For each transition it also retains the
identity between the two local lifts, uniformly on the disc. -/
theorem family_disc_jets (h : familyIn (D := T) A c H u F) :
    (∀ i x, ∀ p ∈ F.domain i x, DiscJets (T := T) (F.coeff i x) p (F.domain i x)) ∧
    ∀ i x j y (p : Loc T), p ∈ F.domain i x → meets (D := T) c i j p →
      transition (D := T) c i j p ∈ F.domain j y →
      ∃ g : Loc T → G, ∀ l, g p ∈ (H.c l).source →
        DiscJets (T := T) (H.c l ∘ g) p
          {w | g w ∈ (H.c l).source ∧
            F.lift j y w.2 (transition (D := T) c i j w).1 =
              (A w.2).R (g w) (F.lift i x w.2 w.1)} := by
  constructor
  · intro i x p hp
    exact jointAt_patch (h.2.1 i x p hp).2 ((h.1 i x).1.eventually_mem hp)
  · intro i x j y p hp hm hq
    obtain ⟨g,hg,he⟩ := h.2.2 i x j y p hp hm hq
    refine ⟨g,fun l hl => jointAt_patch (hg.2 l hl) ?_⟩
    exact (hg.1.eventually ((H.c l).open_source.mem_nhds hl)).and he

end ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
