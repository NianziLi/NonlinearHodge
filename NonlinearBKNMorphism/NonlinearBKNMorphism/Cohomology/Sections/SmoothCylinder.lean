import NonlinearBKNMorphism.Cohomology.Sections.RelativeSmoothing
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Tactic.Linarith

/-!
# From a continuous homotopy to a smooth cylinder

The two ends of a continuous homotopy between smooth maps are
extended by constants in time. Relative smoothing on a compact strip
leaves the prescribed endpoint maps unchanged.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Set Filter Topology
open scoped Manifold ContDiff

variable {E H S F N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [CompactSpace S] [T2Space S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

local notation "J" => 𝓘(ℝ,F)
local notation "K" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) I)

/-- A continuous homotopy between smooth maps from a compact manifold
can be replaced by a smooth homotopy on the whole real cylinder. -/
theorem smooth_homotopy {f g : S → N} (hf : ContMDiff I J ∞ f)
    (hg : ContMDiff I J ∞ g)
    (h : ContinuousMap.Homotopic ⟨f,hf.continuous⟩ ⟨g,hg.continuous⟩) :
    ∃ G : ℝ × S → N, ContMDiff K J ∞ G ∧ (∀ s, G (0,s) = f s) ∧ ∀ s, G (1,s) = g s := by
  obtain ⟨P⟩ := h
  let q := fun z : ℝ × S => P.extend (2 * z.1 - 1/2) z.2
  let A := Icc (1/4 : ℝ) (3/4) ×ˢ (univ : Set S)
  let D := ({0,1} : Set ℝ) ×ˢ (univ : Set S)
  have hF : Continuous q := by
    exact (P.extend.continuous.comp
      ((continuous_const.mul continuous_fst).sub continuous_const)).eval continuous_snd
  have left (z : ℝ × S) (hz : z.1 ≤ 1/4) : q z = f z.2 :=
    P.extend_apply_of_le_zero (show 2 * z.1 - 1/2 ≤ 0 by linarith) z.2
  have right (z : ℝ × S) (hz : 3/4 ≤ z.1) : q z = g z.2 :=
    P.extend_apply_of_one_le (show 1 ≤ 2 * z.1 - 1/2 by linarith) z.2
  have hA : IsCompact A := isCompact_Icc.prod isCompact_univ
  have hD : IsClosed D := ((Set.finite_singleton (1:ℝ)).insert 0).isClosed.prod isClosed_univ
  have had : Disjoint A D := by
    refine Set.disjoint_left.mpr ?_
    intro z ha hd
    have hmem : z.1 ∈ Icc (1/4 : ℝ) (3/4) := ha.1
    rcases (show z.1 = 0 ∨ z.1 = 1 from hd.1) with h₀ | h₁
    · linarith [hmem.1]
    · linarith [hmem.2]
  obtain ⟨G, -, he, hs⟩ := relative_smoothing (F := F) K hF hA hD had
  refine ⟨G,?_,fun s => (he (show ((0:ℝ),s) ∈ D by simp [D])).trans
    (left (0,s) (by norm_num)),fun s => (he (show ((1:ℝ),s) ∈ D by simp [D])).trans
      (right (1,s) (by norm_num))⟩
  intro z
  refine hs z ?_
  rcases lt_or_ge z.1 (1/4) with h₀ | h₀
  · right
    apply ((hf.comp (contMDiff_snd (I := 𝓘(ℝ,ℝ)) (M := ℝ))).contMDiffAt).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h₀)] with y hy
    exact left y (le_of_lt hy)
  rcases lt_or_ge (3/4) z.1 with h₁ | h₁
  · right
    apply ((hg.comp (contMDiff_snd (I := 𝓘(ℝ,ℝ)) (M := ℝ))).contMDiffAt).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h₁)] with y hy
    exact right y (le_of_lt hy)
  exact Or.inl ⟨⟨h₀,h₁⟩,mem_univ _⟩

end NonlinearBKNMorphism.Bochner
