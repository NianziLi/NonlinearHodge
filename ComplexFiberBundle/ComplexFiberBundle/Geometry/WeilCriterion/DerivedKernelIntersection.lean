import ComplexFiberBundle.Geometry.WeilCriterion.TopologicalGroupCover
import ComplexFiberBundle.Geometry.WeilCriterion.SubgroupIdentityAtlas

/-! A finite intersection inside the given universal covering group.
Neither a covering of the commutator subgroup nor a lift of its
inclusion needs to be supplied. -/

noncomputable section
open Filter Function Set Topology
open scoped ContDiff Manifold Topology
open ComplexFiberBundle.Algebra.LieAlgebras
open ComplexFiberBundle.Algebra.LieAlgebras.MatrixLie
open NonlinearHodge NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Weil

namespace ComplexFiberBundle.Algebra.LieGroups
set_option maxHeartbeats 2400000
universe u


/-- Construct a simply connected covering group using a complex atlas
only to obtain the local topological hypotheses on the base. -/
theorem chartedUniversalGroupCover
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : Type u) [TopologicalSpace D] [Group D] [IsTopologicalGroup D]
    [ConnectedSpace D] [ChartedSpace E D] :
    ∃ (V : Type u) (_ : TopologicalSpace V) (_ : Group V) (_ : IsTopologicalGroup V)
      (_ : SimplyConnectedSpace V) (q : V →* D), IsCoveringMap q := by
  let := NormedSpace.restrictScalars ℝ ℂ E
  let : LocallyPathConnectedSpace D := ChartedSpace.locallyPathConnectedSpace E D
  apply topologicalGroupCover
  intro x
  obtain ⟨U,hx,hU,_,h⟩ := Suspension.exists_contractible_chart_neighborhood
    (V := E) x isOpen_univ (mem_univ _)
  let : ContractibleSpace U := h
  exact ⟨U,hx,hU,inferInstance⟩

open private identityComponentOfCenter from ComplexFiberBundle.Algebra.LieGroups.FiniteDerivedCoverKernel

/-- The intersection of the deck kernel with the derived
subgroup is finite, with only the given covering of G as input. -/
theorem finiteDerivedIntersection
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] [ChartedSpace F G] [LieGroup 𝓘(ℂ,F) ⊤ G]
    {S : Type*} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [T2Space S]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E S] [LieGroup 𝓘(ℂ,E) ⊤ S]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (r : ℕ) (i : L ≃ₗ[ℂ] E)
    (hbracket : (originChart E S).Models i)
    (hr : LieAlgebra.radical ℂ L = ⊥)
    (q : (Fin r → ℂ)ˣ × S →* G)
    (hq : Surjective q ∧ Continuous q ∧ IsOpenMap q ∧ Finite q.ker ∧
      (∀ y : (Fin r → ℂ)ˣ × S, q y = 1 →
        ∀ x : (Fin r → ℂ)ˣ × S, y * x = x * y) ∧
      ContDiffAt ℂ ⊤ (fun p : (Fin r → ℂ) × E =>
        chartAt F (1 : G)
          (q (complexTorusExponential p.1,(originChart E S).pt p.2))) 0)
    {W : Type u} [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] [SimplyConnectedSpace W]
    (qG : W →* G) (hG : IsCoveringMap qG) :
    Finite ↥(qG.ker ⊓ MatrixLie.words W : Subgroup W) := by
  let D := MatrixLie.words G
  obtain ⟨Z,hZ⟩ := identityComponentOfCenter G
  obtain ⟨_,hc,⟨g,d,_,had,_⟩,_⟩ :=
    reductiveUniversalCoverProduct.{_, _, 0, 0, 0, 0, 0, 0, _, _, _}
      (F := F) r i hbracket hr q hq Z hZ
  let : ConnectedSpace D := isConnected_iff_connectedSpace.mp hc
  obtain ⟨charts⟩ := adaptedSubgroupAtlas had
  let : ChartedSpace E D := charts
  obtain ⟨V,topV,groupV,tgV,scV,qD,hD⟩ := chartedUniversalGroupCover E D
  let := NormedSpace.restrictScalars ℝ ℂ E
  let : LocallyPathConnectedSpace D := ChartedSpace.locallyPathConnectedSpace E D
  let inc : D →ₜ* G := ⟨D.subtype,continuous_subtype_val⟩
  obtain ⟨j,hj⟩ := liftCoveringHom qD hD qG hG inc
  obtain ⟨_,_,hf,_,hsub,heq⟩ :=
    finiteDerivedCoverKernel (F := F) r i hbracket hr q hq qG hG
      qD hD j j.continuous j.map_one hj
  rw [heq] at hsub
  exact Set.finite_coe_iff.mpr (((Set.finite_coe_iff.mp hf).image j).subset hsub)

end ComplexFiberBundle.Algebra.LieGroups
end
