import NonlinearBKNMorphism.Geometry.ClassicalBundles.MatrixExponential
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Lie group structures for the affine matrix realization

The local logarithm charts make the matrix coordinate map holomorphic.
The holomorphic group operations give complex and real smooth Lie group
structures. Both structures are supplied as theorems for local use.
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

open NonlinearBKNMorphism.Subfibrations
open scoped Manifold ContDiff

variable (G : ReductiveGroup)

local notation "I" => 𝓘(ℂ,G.Lie)
local notation "J" => 𝓘(ℝ,G.Lie)

theorem embed_holomorphic : MDifferentiable I 𝓘(ℂ,Slot G.n → ℂ) G.embed := by
  intro x
  exact ⟨G.embedding.continuous.continuousAt.continuousWithinAt,
    (G.embed_chart_back x _).differentiableWithinAt⟩

local instance : ChartedSpace (G.Lie × G.Lie) (G.MatrixCarrier × G.MatrixCarrier) :=
  prodChartedSpace G.Lie G.MatrixCarrier G.Lie G.MatrixCarrier

theorem matrixLieGroupComplex : LieGroup I ∞ G.MatrixCarrier := by
  refine {
    toIsManifold := inferInstance
    contMDiff_mul := ?_
    contMDiff_inv := holomorphic_smooth G.matrixInv_holomorphic }
  have hm := G.matrixMul_holomorphic
  rw [← modelWithCornersSelf_prod] at hm ⊢
  have : IsManifold 𝓘(ℂ,G.Lie × G.Lie) 1 (G.MatrixCarrier × G.MatrixCarrier) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod G.MatrixCarrier G.MatrixCarrier
  exact holomorphic_smooth hm

theorem matrixLieGroupReal : LieGroup J ∞ G.MatrixCarrier := by
  have h := G.matrixLieGroupComplex
  refine {
    toIsManifold := realAtlasOfComplex _ _
    contMDiff_mul := ?_
    contMDiff_inv := smooth_of_complex h.contMDiff_inv }
  have hm := h.contMDiff_mul
  rw [← modelWithCornersSelf_prod] at hm ⊢
  exact smooth_of_complex hm

theorem matrixSigmaCompact : SigmaCompactSpace G.MatrixCarrier := by
  have h : Topology.IsClosedEmbedding G.embed := ⟨G.embedding,G.isClosed_range_coord⟩
  exact h.sigmaCompactSpace

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
