import ComplexFiberBundle.Geometry.WeilCriterion.DerivedKernelIntersection
import ComplexFiberBundle.Topology.Surfaces.PolygonEdgePresentation

/-! The ordered surface relator in a universal covering group.
The fundamental-group map used here records the actual endpoint of a
lift from the identity, undoing the inverse displacement convention. -/

noncomputable section
open Filter Function Set Topology
open scoped ContDiff Manifold Topology
open ComplexFiberBundle.Algebra.LieAlgebras
open ComplexFiberBundle.Algebra.LieAlgebras.MatrixLie
open NonlinearHodge NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Weil

namespace ComplexFiberBundle.Algebra.LieGroups
set_option maxHeartbeats 2400000
universe u

open NzLean.HolomorphicConnections.PolygonEdgePresentation

section Endpoint
variable {G W : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G] [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] [SimplyConnectedSpace W]
    (qG : W →* G) (hG : IsCoveringMap qG)

open private subgroupAllOfNeighborhood from ComplexFiberBundle.Algebra.LieGroups.FiniteDerivedCoverKernel

omit [IsTopologicalGroup W] [SimplyConnectedSpace W] in
include hG in
theorem groupCoverSurjective : Surjective qG := by
  obtain ⟨s,_,_,hs⟩ := coveringSectionNear hG (1 : W)
  rw [map_one] at hs
  apply subgroupAllOfNeighborhood qG.range
  filter_upwards [hs] with x hx
  exact ⟨s x,hx⟩

private def kernelInversion : qG.ker ≃* qG.ker where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := by
    intro x y
    rw [mul_inv_rev]
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp (covering_kernel_le_center qG hG
      (qG.ker.inv_mem x.property)) (y.val⁻¹)

/-- The multiplicative identification given by positive endpoints. -/
def endpointKernelEquiv : FundamentalGroup G 1 ≃* qG.ker :=
  (fundamentalGroupEquivCoverKernel qG hG (groupCoverSurjective qG hG)).trans
    (kernelInversion qG hG)

theorem endpointKernelEquiv_fromPath (γ : Path (1 : G) 1) :
    (endpointKernelEquiv qG hG
      (FundamentalGroup.fromPath (X := TopCat.of G) (x := 1) (Path.Homotopic.Quotient.mk γ))).val =
      (Suspension.coverEndpoint hG γ ⟨1,qG.map_one⟩).val := by
  change (fundamentalGroupEquivCoverKernel qG hG (groupCoverSurjective qG hG)
    (FundamentalGroup.fromPath (X := TopCat.of G) (x := 1) (Path.Homotopic.Quotient.mk γ))).val⁻¹ = _
  exact (congrArg Inv.inv (fundamentalGroupEquivCoverKernel_fromPath qG hG
    (groupCoverSurjective qG hG) γ)).trans (inv_inv _)
end Endpoint

private theorem relOn_eq_handleWord {W : Type*} [Group W] {g : ℕ}
    (u : Letter g → W) (l : List (Fin g)) :
    FreeGroup.lift u (relOn l) = handleWord u l := by
  induction l with
  | nil =>
    rw [relOn,map_one]
    rfl
  | cons i l ih =>
    rw [relOn,map_mul,ih]
    simp only [commWord,map_mul,map_inv,FreeGroup.lift_apply_of]
    rfl

/-- Lifting generators of an actual surface representation puts the
oriented relator in the deck kernel. -/
theorem relatorLiftsToKernel {G W : Type*} [Group G] [Group W] {g : ℕ}
    (qG : W →* G) (u : Letter g → W) (h : FreeGroup.lift (qG ∘ u) (relator g) = 1) :
    FreeGroup.lift u (relator g) ∈ qG.ker := by
  change qG (FreeGroup.lift u (relOn (List.finRange g))) = 1
  rw [relOn_eq_handleWord,map_handleWord,← relOn_eq_handleWord]
  exact h

/-- The relator is unchanged under any replacement of generator lifts. -/
theorem relatorIndependent {G W : Type u} [Group G] [Group W] [TopologicalSpace G]
    [TopologicalSpace W] [IsTopologicalGroup W] [PreconnectedSpace W] {g : ℕ}
    (qG : W →* G) (hG : IsCoveringMap qG) (u v : Letter g → W)
    (he : ∀ j, qG (u j) = qG (v j)) :
    FreeGroup.lift u (relator g) = FreeGroup.lift v (relator g) := by
  rw [relator,relOn_eq_handleWord,relOn_eq_handleWord]
  exact handleWord_lift_independent qG (covering_kernel_le_center qG hG) he _

theorem relator_mem_words {W : Type*} [Group W] {g : ℕ} (u : Letter g → W) :
    FreeGroup.lift u (relator g) ∈ MatrixLie.words W := by
  suffices ∀ l : List (Fin g), FreeGroup.lift u (relOn l) ∈ MatrixLie.words W from
    this (List.finRange g)
  intro l
  induction l with
  | nil =>
    rw [relOn,map_one]
    exact (MatrixLie.words W).one_mem
  | cons i l ih =>
    rw [relOn,map_mul]
    refine (MatrixLie.words W).mul_mem ?_ ih
    simp only [commWord,map_mul,map_inv]
    exact MatrixLie.word_mem _ _

variable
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
    (qG : W →* G) (hG : IsCoveringMap qG)

include hbracket hr hq hG in
/-- Torsion holds in the actual kernel, including for the empty word. -/
theorem relatorTorsion {g : ℕ} (u : Letter g → W)
    (h : FreeGroup.lift u (relator g) ∈ qG.ker) :
    IsOfFinOrder (⟨FreeGroup.lift u (relator g),h⟩ : qG.ker) := by
  let K := qG.ker ⊓ MatrixLie.words W
  let : Finite K := finiteDerivedIntersection (F := F) r i hbracket hr q hq qG hG
  let x : K := ⟨_,h,relator_mem_words u⟩
  obtain ⟨n,hn,he⟩ := (isOfFinOrder_of_finite x).exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,?_⟩
  apply Subtype.ext
  exact congrArg (fun y : K => y.val) he

include hbracket hr hq hG in
/-- Whenever the lifted boundary word computes the class, the class is
torsion in the actual fundamental group of G. -/
theorem relatorClassTorsion {g : ℕ} (u : Letter g → W) (c : FundamentalGroup G 1)
    (he : (endpointKernelEquiv qG hG c).val = FreeGroup.lift u (relator g)) :
    IsOfFinOrder c := by
  let e := endpointKernelEquiv qG hG
  have hm : FreeGroup.lift u (relator g) ∈ qG.ker := he ▸ (e c).property
  have h : e c = ⟨_,hm⟩ := Subtype.ext he
  obtain ⟨n,hn,hpow⟩ :=
    (relatorTorsion (F := F) r i hbracket hr q hq qG hG u hm).exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,e.injective ?_⟩
  rw [map_pow,map_one,h]
  exact hpow

end ComplexFiberBundle.Algebra.LieGroups
end
