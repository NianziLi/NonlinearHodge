import NonlinearBKNMorphism.Geometry.Correspondence.MatrixFaithful
import NonlinearBKNMorphism.Geometry.Correspondence.MatrixSlice

/-!
# The matrix group as a local holomorphic factor

Use its faithful action to obtain a local slice through the identity.
The exponential of the first coordinate is a group-valued projection
defined on a neighborhood of the identity in the full matrix algebra.
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

open NonlinearBKNMorphism NonlinearBKNMorphism.Dolbeault NonlinearHodge.PaperGeometry
open NonlinearBKNMorphism.ClassicalBundles.Principal Filter Set
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate

variable (G : ReductiveGroup)

theorem matrixRep_exp_deriv :
    HasFDerivAt (G.matrixRep ∘ G.matrixExp) G.lieRep 0 :=
  (forwardBlock G.n).hasFDerivAt.comp 0 G.ambientExp_deriv

theorem matrixRep_exp_analytic : ContDiffAt ℂ ω (G.matrixRep ∘ G.matrixExp) 0 := by
  have hd : Differentiable ℂ (G.matrixRep ∘ G.matrixExp) :=
    (forwardBlock G.n).differentiable.comp G.ambientExp_diff
  exact (MultiComplexRegularity.differentiableOn_analyticOnNhd isOpen_univ
    hd.differentiableOn 0 (mem_univ _)).contDiffAt

/-- A holomorphic retraction in exponential coordinates, equivariant
under multiplication on the left by sufficiently small exponentials. -/
theorem group_slice :
    ∃ r : Square G.n → G.Lie, r 1 = 0 ∧
      ∀ᶠ b in 𝓝 1, ContDiffAt ℂ ω r b ∧ ∀ᶠ v in 𝓝 0,
        G.matrixExp (r (G.matrixRep (G.matrixExp v) * b)) =
          G.matrixExp v * G.matrixExp (r b) := by
  let f := G.matrixRep ∘ G.matrixExp
  have he : f 0 = 1 := by rw [show f 0 = G.matrixRep (G.matrixExp 0) from rfl,
    G.matrixExp_zero,G.matrixRep_one]
  have hp : ∀ᶠ p in 𝓝 ((0 : G.Lie),(0 : G.Lie)),
      f (G.expFrame.mul p) = f p.1 * f p.2 := by
    filter_upwards [G.exp_product] with p h
    have heq : G.matrixExp (G.expFrame.mul p) = G.matrixExp p.1 * G.matrixExp p.2 := by
      apply G.embedding.injective
      rw [G.embed_mul]
      exact h
    unfold f
    rw [Function.comp_apply,heq,G.matrixRep_mul]
    rfl
  obtain ⟨r,h₁,hr⟩ := MatrixSlice.exists_read
    (B := Square G.n) (V := G.Lie) matrixProduct 1 one_mul mul_one mul_assoc
    G.lieRep f G.matrixRep_exp_analytic he G.matrixRep_exp_deriv G.lieRep_injective
    G.expFrame.mul G.expFrame.smooth.continuousAt G.expFrame.left.self_of_nhds hp
  refine ⟨r,h₁,?_⟩
  filter_upwards [hr] with b hb
  refine ⟨hb.1,?_⟩
  filter_upwards [hb.2] with v hv
  apply G.matrixRep_injective
  rw [G.matrixRep_mul]
  exact hv

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
