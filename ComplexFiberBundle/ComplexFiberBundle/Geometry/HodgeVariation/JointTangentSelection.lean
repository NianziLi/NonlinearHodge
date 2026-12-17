import ComplexFiberBundle.Geometry.HodgeVariation.JointReadout
noncomputable section
open Set Filter
open scoped Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
set_option maxHeartbeats 2400000

/-- Select representatives in a linear system of equations over each
class. Neither their uniqueness nor finite dimensionality is needed. -/
theorem select_solutions {A B M Q R : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup Q] [Module ℂ Q]
    [AddCommGroup R] [Module ℂ R]
    (P : Submodule ℂ A) (π : A →ₗ[ℂ] Q) (K : B →ₗ[ℂ] M)
    (σ : A →ₗ[ℂ] R) (L : B →ₗ[ℂ] R)
    (hs : ∀ y, ∃ s ∈ P, π s = y ∧ ∃ z, K z = 0 ∧ L z = σ s) :
    ∃ (β : Q →ₗ[ℂ] A) (T : Q →ₗ[ℂ] B), ∀ y,
      β y ∈ P ∧ π (β y) = y ∧ K (T y) = 0 ∧ L (T y) = σ (β y) := by
  let S : Submodule ℂ (A × B) := {
    carrier := {x | x.1 ∈ P ∧ K x.2 = 0 ∧ L x.2 = σ x.1}
    zero_mem' := ⟨P.zero_mem,map_zero K,(map_zero L).trans (map_zero σ).symm⟩
    add_mem' := by
      intro x y hx hy
      refine ⟨P.add_mem hx.1 hy.1,?_,?_⟩
      · rw [Prod.snd_add,map_add,hx.2.1,hy.2.1,add_zero]
      · rw [Prod.snd_add,Prod.fst_add,map_add,map_add,hx.2.2,hy.2.2]
    smul_mem' := by
      intro c x hx
      refine ⟨P.smul_mem c hx.1,?_,?_⟩
      · rw [Prod.smul_snd,map_smul,hx.2.1,smul_zero]
      · rw [Prod.smul_snd,Prod.smul_fst,map_smul,map_smul,hx.2.2] }
  let a := (LinearMap.fst ℂ A B).comp S.subtype
  let b := (LinearMap.snd ℂ A B).comp S.subtype
  let q := π.comp a
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨s,hs,he,z,hk,hl⟩ := hs y
    exact ⟨⟨(s,z),hs,hk,hl⟩,he⟩
  obtain ⟨t,ht⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  exact ⟨a.comp t,b.comp t,fun y =>
    ⟨(t y).property.1,DFunLike.congr_fun ht y,(t y).property.2⟩⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J}


variable {α : Type} [Fintype α] {W : α → Set ℂ} [∀ a, CompactSpace (W a)]
    (i : α → ι) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : X, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ W a)

include hc in
theorem finite_classes_of_restrictions (β : JointTangent P →ₗ[ℂ] semiharmonicTriples P)
    (hβ : ∀ y, jointClass P (β y) = y)
    (ht : ∀ (a : α) (r : Row L),
      IsCompact (closure {u : ContinuousMap (W a) ℂ | ∃ y,
        ‖readRows P i hw (β y)‖ ≤ 1 ∧ readRows P i hw (β y) a r = u})) :
    FiniteDimensional ℂ (JointTangent P) := by
  let A := (readRows P i hw).comp β
  have hi : Function.Injective A := by
    intro u v he
    have hz : A (u - v) = 0 := by rw [map_sub,he,sub_self]
    apply sub_eq_zero.mp
    rw [← hβ (u - v)]
    apply value_zero
    intro x
    obtain ⟨a,ha,hz'⟩ := hc x
    refine ⟨i a,ha,fun r => ?_⟩
    exact congrArg (fun t : ∀ b : α, Row L → ContinuousMap (W b) ℂ =>
      t a r ⟨j.e (i a) x,hz'⟩) hz
  apply finite_of_precompact A hi
  have h := isCompact_univ_pi (fun a => isCompact_univ_pi (ht a))
  apply h.of_isClosed_subset isClosed_closure
  apply closure_minimal _ h.isClosed
  rintro z ⟨⟨y,rfl⟩,hy⟩ a _ r _
  exact subset_closure ⟨y,mem_closedBall_zero_iff.mp hy,rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
