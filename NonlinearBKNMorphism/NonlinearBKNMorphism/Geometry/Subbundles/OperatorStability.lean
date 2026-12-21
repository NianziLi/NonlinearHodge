import NonlinearBKNMorphism.Geometry.Subbundles.OperatorAtlas

/-!
# Invariance of a subspace under the actual connection and Higgs field

In unitary bundle frames the lower block records failure to preserve
the given subspace. The Higgs test uses the (0,1) part of the Chern
connection and the Higgs field. The flat test uses the full real
connection including the Higgs field and its adjoint.
-/

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace ComplexConjugate Matrix Matrix.Norms.Elementwise
open Filter Set Complex Matrix
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas

open Subbundles.Adapted

variable {E G U Z : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype U] [Fintype Z] [DecidableEq U] [DecidableEq Z]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (e : OrthonormalBasis (U ⊕ Z) ℂ E) (d : OrthonormalBasis U ℂ G)
    (j : G →ₗᵢ[ℂ] E) (hj : ∀ u, j (d u) = e (.inl u))

def Stable (A : E →L[ℂ] E) : Prop := ∀ v, A (j v) ∈ Set.range j

theorem matrix_adjoint (M : E →L[ℂ] E) : matrixOf e M.adjoint = (matrixOf e M)ᴴ := by
  ext i k
  rw [conjTranspose_apply,matrixOf_apply,matrixOf_apply,ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

include hj

theorem stable_iff (M : E →L[ℂ] E) :
    Stable j M ↔ (matrixOf e M).toBlocks₂₁ = 0 := by
  let F := LinearMap.range j.toLinearMap
  constructor
  · intro h
    ext a b
    change matrixOf e M (.inr a) (.inl b) = 0
    rw [matrixOf_apply,← hj]
    obtain ⟨v,hv⟩ := h (d b)
    rw [← hv,← d.toBasis.sum_repr v,map_sum,inner_sum]
    apply Finset.sum_eq_zero
    intro u _
    rw [map_smul,inner_smul_right,OrthonormalBasis.coe_toBasis,hj,
      e.orthonormal.2 (show Sum.inr a ≠ (Sum.inl u : U ⊕ Z) by simp)]
    exact mul_zero _
  · intro h v
    change M (j v) ∈ F
    rw [← d.toBasis.sum_repr v,map_sum,map_sum]
    refine F.sum_mem fun a _ => ?_
    rw [map_smul,map_smul,OrthonormalBasis.coe_toBasis,hj]
    apply F.smul_mem
    rw [← e.toBasis.sum_repr (M (e (.inl a)))]
    apply F.sum_mem
    rintro (b|c) _
    · exact F.smul_mem _ (show e (.inl b) ∈ F from ⟨d b,hj b⟩)
    · have hc : matrixOf e M (.inr c) (.inl a) = 0 :=
        congrFun (congrFun h c) a
      rw [matrixOf_apply] at hc
      rw [OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,hc,zero_smul]
      exact F.zero_mem

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

def antiPart (L : B →L[ℝ] E →L[ℂ] E) (v : B) : E →L[ℂ] E :=
  (2 : ℂ)⁻¹ • (L v + I • L (I • v))

def totalPart (L M : B →L[ℝ] E →L[ℂ] E) (v : B) : E →L[ℂ] E :=
  L v + (M v + (M v).adjoint)

theorem stable_higgs (L M : B →L[ℝ] E →L[ℂ] E) (hl : ∀ v, IsSkew (L v))
    (hm : ∀ v, M (I • v) = I • M v) (v : B) :
    (pair (matrixPart e L v) (matrixPart e M v)).Higgs ↔
      Stable j (antiPart L v) ∧ Stable j (M v) := by
  rw [stable_iff e d j hj,stable_iff e d j hj,holomorphic_matrixPart e M hm,
    matrixPart_apply,antiPart,map_smul (matrixOf e),map_add (matrixOf e),map_smul (matrixOf e)]
  have he := anti_eq _ _ (matrixOf_skew e _ (hl v)) (matrixOf_skew e _ (hl (I • v)))
  unfold anti at he
  rw [he]
  rfl

theorem stable_flat (L M : B →L[ℝ] E →L[ℂ] E) (hl : ∀ v, IsSkew (L v))
    (hm : ∀ v, M (I • v) = I • M v) (v : B) :
    (pair (matrixPart e L v) (matrixPart e M v)).Flat ↔
      Stable j (totalPart L M v) ∧ Stable j (totalPart L M (I • v)) := by
  have he (u : B) : matrixOf e (totalPart L M u) =
      skew (matrixPart e L u) + Subbundles.Adapted.symm (matrixPart e M u) := by
    rw [skew_matrixPart e _ hl,holomorphic_matrixPart e M hm, totalPart,map_add,map_add,
      matrix_adjoint]
    rfl
  rw [flat_real,stable_iff e d j hj,stable_iff e d j hj,he,he,map_smul,map_smul]

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas
