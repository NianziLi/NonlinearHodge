import NonlinearBKNMorphism.Analysis.ChernLu.CartanPair
import NonlinearBKNMorphism.Analysis.ChernLu.CartanFactors

/-!
# Rank and complex symmetric factors for a Cartan decomposition

A real subspace invariant under the curvature operators has commuting
orthogonal complement. The bracket formula for the Toledo character
then implies that each factor is complex. In particular, the only
scale condition needed is on each irreducible symmetric factor.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.CartanPair

open Coupling.Global Coupling.Associated Semisimple
open scoped Manifold ContDiff InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {G E V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {p : E →L[ℝ] V} (A : CartanPair G p)

/-- Maximal dimension of an abelian real subspace of the Cartan complement. -/
def rank : ℕ := sSup {n : ℕ | ∃ S : Submodule ℝ V,
    (∀ x ∈ S, ∀ y ∈ S, commutator G (A.i x) (A.i y) = 0) ∧ Module.finrank ℝ S = n}

variable [FiniteDimensional ℂ V] (hd : Closed G p)

theorem commute {x y : V} (h : ⟪A.op x y x,y⟫_ℝ = 0) : commutator G (A.i x) (A.i y) = 0 := by
  rw [A.pairing] at h
  rw [← bracket_apply]
  by_contra hn
  exact (A.negative _ (A.odd _ _) hn).ne h

theorem flat_iff (x y : V) : A.op x y = 0 ↔ commutator G (A.i x) (A.i y) = 0 := by
  constructor
  · intro h
    exact A.commute (by rw [h,zero_apply,inner_zero_left])
  · intro h
    ext z
    rw [← bracket_apply] at h
    rw [A.op_apply]
    rw [h,map_zero,zero_apply,map_zero,zero_apply]

theorem rank_eq : (A.curvature hd).rank = A.rank := by
  unfold SymmetricCurvature.rank SymmetricCurvature.IsFlat rank
  simp only [curvature,A.flat_iff]

theorem invariant_complex (χ : E →L[ℝ] ℝ)
    (hχ : ∀ a b : E, χ (commutator G a b) = ⟪Complex.I • p a,p b⟫_ℝ)
    {S : Submodule ℝ V} (hs : (A.curvature hd).Invariant S) (v : V) (hv : v ∈ S) :
    Complex.I • v ∈ S := by
  rw [← S.orthogonal_orthogonal]
  intro y hy
  have hh : ⟪A.op v y v,y⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (S.inner_left_of_mem_orthogonal (hs.op_mem v y v hv) hy)
  have he := hχ (A.i v) (A.i y)
  rw [A.commute hh,map_zero,A.right,A.right] at he
  rw [real_inner_comm]
  exact he.symm

end NonlinearBKNMorphism.ChernLu.Normal.CartanPair
