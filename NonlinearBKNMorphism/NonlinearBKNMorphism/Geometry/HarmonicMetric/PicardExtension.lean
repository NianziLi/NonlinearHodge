import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardArc
import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardEmbedding
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth extension from a closed embedded fiber

Extend along a local left inverse near each point of the image. The
embedding transfers the neighborhood where the retraction identity holds
to a neighborhood in the ambient space. The open complement allows
an unconstrained local extension off the image. As in
`FiberPotentialExtension`, glue by a smooth partition of unity.
-/

noncomputable section
open Filter Topology Set
open scoped Manifold ContDiff

namespace NonlinearBKNMorphism.Subfibrations

variable {E F X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [SigmaCompactSpace X]
  [TopologicalSpace Y] [ChartedSpace F Y] {i : Y → X}

/-- Smooth local left inverses suffice for this extension argument. -/
theorem extend_of_local_retractions [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    (hi : IsClosedEmbedding i)
    (hl : ∀ y, ∃ g : X → Y, (∃ U ∈ 𝓝 (i y), ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g U) ∧
      g ∘ i =ᶠ[𝓝 y] id)
    (φ : Y → ℝ) (hφ : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,ℝ) ∞ φ) :
    ∃ u : X → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u ∧ u ∘ i = φ := by
  let T := fun x : X => {b : ℝ | ∀ z : Y, i z = x → b = φ z}
  have ht : ∀ x, Convex ℝ (T x) := by
    intro x b hb c hc a d _ _ he z hz
    rw [hb z hz, hc z hz, ← add_smul, he, one_smul]
  have he (x : X) : ∃ U ∈ 𝓝 x, ∃ f : X → ℝ,
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f U ∧ ∀ w ∈ U, f w ∈ T w := by
    by_cases hx : x ∈ range i
    · obtain ⟨y,rfl⟩ := hx
      obtain ⟨g,⟨U,hU,hg⟩,hgi⟩ := hl y
      have ht' : {z | g (i z) = z} ∈ 𝓝 y := hgi
      rw [hi.isEmbedding.isInducing.nhds_eq_comap] at ht'
      obtain ⟨V,hV,hz⟩ := mem_comap.mp ht'
      refine ⟨U ∩ V, inter_mem hU hV, φ ∘ g,
        (hφ.comp_contMDiffOn hg).mono inter_subset_left, ?_⟩
      rintro _ hw z rfl
      exact congrArg φ (show g (i z) = z from hz hw.2)
    · refine ⟨(range i)ᶜ, hi.isClosed_range.isOpen_compl.mem_nhds hx, fun _ => 0,
        contMDiffOn_const, ?_⟩
      intro w hw z hz
      exact (hw ⟨z,hz⟩).elim
  obtain ⟨u,hu⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,E) ht he
  exact ⟨u,u.contMDiff,funext fun z => hu _ z rfl⟩

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) 1 X] [IsManifold 𝓘(ℂ,F) 1 Y]

/-- On complex manifolds a local holomorphic left inverse provides the
smooth extension. A complex C¹ germ suffices by holomorphic regularity. -/
theorem extend_of_holomorphic_leftInverse (hi : IsClosedEmbedding i)
    (hl : ∀ y, ∃ g : X → Y, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g (i y) ∧
      g ∘ i =ᶠ[𝓝 y] id)
    (φ : Y → ℝ) (hφ : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,ℝ) ∞ φ) :
    ∃ u : X → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u ∧ u ∘ i = φ := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E
  let _ := complexAtlasSmooth E X
  let _ := realAtlasOfComplex E X
  refine extend_of_local_retractions hi ?_ φ hφ
  intro y
  obtain ⟨g,hg,hgi⟩ := hl y
  have hg₁ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) 1 g (i y) := hg.of_le (by simp)
  obtain ⟨U,hU,hu⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hg₁
  obtain ⟨V,hVU,hV,hy⟩ := mem_nhds_iff.mp hU
  exact ⟨g, ⟨V,hV.mem_nhds hy,smoothOn_of_complex hV
    (holomorphic_smoothOn hV ((hu.mono hVU).mdifferentiableOn one_ne_zero))⟩,hgi⟩

end NonlinearBKNMorphism.Subfibrations

namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] [CompactSpace S]
  [IsManifold 𝓘(ℂ,ℂ) ∞ S] (B : Branch S)

/-- Extend an arbitrary smooth potential from the ruled surface over s
to the entire Picard family, including the branch fiber. -/
theorem extend_insert (s : S) (φ : Twisted (B.twist s) → ℝ)
    (hφ : ContMDiff 𝓘(ℝ,Coord 2) 𝓘(ℝ,ℝ) ∞ φ) :
    ∃ u : B.atlas.Projective → ℝ, ContMDiff 𝓘(ℝ,(ℂ × ℂ) × ℂ) 𝓘(ℝ,ℝ) ∞ u ∧
      u ∘ B.insert s = φ :=
  Subfibrations.extend_of_holomorphic_leftInverse (i := B.insert s)
    (B.fiber_closedEmbedding (B.index s) s (B.in_chart s) (B.twist s) rfl)
    (B.fiber_leftInverse (B.index s) s (B.in_chart s) (B.twist s) rfl) φ hφ

end NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
