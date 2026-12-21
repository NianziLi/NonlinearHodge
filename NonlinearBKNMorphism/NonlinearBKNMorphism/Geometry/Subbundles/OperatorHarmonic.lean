import NonlinearBKNMorphism.Geometry.Subbundles.OperatorCriterion
import NonlinearBKNMorphism.Geometry.Subbundles.OperatorEquations

/-!
# Harmonic subbundles in arbitrary adapted vector bundle frames

Complete an orthonormal basis of the invariant subspace by an
orthonormal basis of its orthogonal complement. The degree and
invariance tests below are independent of those auxiliary choices.
-/

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Filter Set Complex
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas

open Bochner MetricTensor MeasureTheory Coupling Coupling.Global Graphs.Hamiltonian
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem adapted_basis (j : G →ₗᵢ[ℂ] E) :
    ∃ (a b : ℕ) (e : OrthonormalBasis (Fin a ⊕ Fin b) ℂ E)
      (d : OrthonormalBasis (Fin a) ℂ G), ∀ u, j (d u) = e (.inl u) := by
  let F := LinearMap.range j.toLinearMap
  let d := stdOrthonormalBasis ℂ G
  let r := stdOrthonormalBasis ℂ Fᗮ
  let l : G ≃ₗ[ℂ] F := LinearEquiv.ofInjective j.toLinearMap j.injective
  let g := F.prodEquivOfIsCompl Fᗮ F.isCompl_orthogonal
  let c := (((d.toBasis.map l).prod r.toBasis).map g)
  have h₁ (u) : c (.inl u) = j (d u) := by
    simp only [c,Module.Basis.map_apply,Module.Basis.prod_apply,Sum.elim_inl,
      Function.comp_apply,LinearMap.coe_inl,OrthonormalBasis.coe_toBasis,g,
      Submodule.coe_prodEquivOfIsCompl',Submodule.coe_zero,add_zero]
    rfl
  have h₂ (u) : c (.inr u) = (r u : E) := by
    simp only [c,Module.Basis.map_apply,Module.Basis.prod_apply,Sum.elim_inr,
      Function.comp_apply,LinearMap.coe_inr,OrthonormalBasis.coe_toBasis,g,
      Submodule.coe_prodEquivOfIsCompl',Submodule.coe_zero,zero_add]
  have hc : Orthonormal ℂ c := by
    constructor
    · rintro (u|u)
      · rw [h₁,j.norm_map,d.norm_eq_one]
      · rw [h₂]
        exact r.norm_eq_one _
    · rintro (u|u) (v|v) huv
      · rw [h₁,h₁,j.inner_map_map]
        exact d.orthonormal.2 (fun h => huv (congrArg Sum.inl h))
      · rw [h₁,h₂]
        exact Submodule.inner_right_of_mem_orthogonal (show j (d u) ∈ F from ⟨d u,rfl⟩) (r v).property
      · rw [h₂,h₁]
        exact Submodule.inner_left_of_mem_orthogonal (show j (d v) ∈ F from ⟨d v,rfl⟩) (r u).property
      · rw [h₂,h₂]
        exact r.orthonormal.2 (fun h => huv (congrArg Sum.inr h))
  refine ⟨_,_,c.toOrthonormalBasis hc,d,fun u => ?_⟩
  rw [Module.Basis.coe_toOrthonormalBasis,h₁]

namespace ProjectiveData.Preserves
variable {B : Type} {S ι : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [T2Space S] [CompactSpace S]
    {m : ℕ} {D : ProjectiveData B S E ι m}
    {j : G →ₗᵢ[ℂ] E} (h : D.Preserves j)
    {L : D.frames.Connection} {M : D.frames.Higgs} (q : Equations L M)
    {η : Subfibrations.TwoForm B S}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hn : 0 < Module.finrank ℂ B)

local instance vectorCriterionBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

include q hn

omit [CompactSpace S] [T2Space S] in
theorem degree_le (hg : HiggsOn j L M) : wedgeDegree η hη (h.connection L).chernForm ≤ 0 := by
  obtain ⟨_,_,e,d,hj⟩ := adapted_basis j
  exact h.degree_nonpos e d hj L M q.metric η hη hn
    (harmonic e D.unitary (aligned_of_preserves e d j D.unitary h hj) q) hg

theorem flat_of_higgs_iff (hg : HiggsOn j L M) :
    FlatOn j L M ↔ wedgeDegree η hη (h.connection L).chernForm = 0 := by
  obtain ⟨_,_,e,d,hj⟩ := adapted_basis j
  exact h.flat_iff_zero e d hj L M q.metric η hη hn
    (harmonic e D.unitary (aligned_of_preserves e d j D.unitary h hj) q) hg

theorem flat_characterization (hd : Subfibrations.ClosedTwo η) :
    FlatOn j L M ↔ HiggsOn j L M ∧ wedgeDegree η hη (h.connection L).chernForm = 0 := by
  obtain ⟨_,_,e,d,hj⟩ := adapted_basis j
  exact h.flat_iff_higgs_zero e d hj L M q.metric η hη hn hd
    (harmonic e D.unitary (aligned_of_preserves e d j D.unitary h hj) q)

end ProjectiveData.Preserves
end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas
