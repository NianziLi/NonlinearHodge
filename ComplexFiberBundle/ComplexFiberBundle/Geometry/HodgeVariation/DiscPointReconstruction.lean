import ComplexFiberBundle.Geometry.HodgeVariation.HiggsDiscRemainder

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
namespace ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

open LieAlgebra
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {Y : Type*} [TopologicalSpace Y] {C : GroupFrame G L n} {P : Principal C j Y}


open Asymptotics
variable [CompactSpace X] [T2Space X] [PreconnectedSpace X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Evaluation at a fixed finite set of points in an arbitrarily prescribed
open coordinate disc has a linear left inverse on quadratic differentials. -/
theorem reconstruct_in_disc (j : CurveAtlas X ι) (i : ι) (x : ℂ) (r : ℝ)
    (hr : 0 < r) (hD : ball x r ⊆ (j.e i).target) :
    ∃ s : Finset (ball x r), ∃ R : (↥s → ℂ) →ₗ[ℂ] (quadratic j),
      ∀ Q : quadratic j, R (fun z => Q.val i z.val.val) = Q := by
  classical
  let := Disc.quadratic_finite j
  let e (z : ball x r) : (quadratic j) →ₗ[ℂ] ℂ :=
    { toFun := fun Q => Q.val i z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨s,hs⟩ := Finset.exists_inf_le (fun z => (e z).ker)
  let E : (quadratic j) →ₗ[ℂ] (↥s → ℂ) := LinearMap.pi fun z => e z
  have hE : E.ker = ⊥ := by
    apply le_bot_iff.mp
    intro Q hQ
    have h : Q ∈ s.inf (fun z => (e z).ker) := by
      rw [Finset.inf_eq_iInf]
      rw [Submodule.mem_iInf]
      intro z
      rw [Submodule.mem_iInf]
      intro hz
      exact congrFun (LinearMap.mem_ker.mp hQ) ⟨z,hz⟩
    rw [Submodule.mem_bot]
    apply quadratic_zero_of_germ Q i (hD (mem_ball_self hr))
    filter_upwards [ball_mem_nhds x hr] with z hz
    exact LinearMap.mem_ker.mp (hs ⟨z,hz⟩ h)
  obtain ⟨R,hR⟩ := E.exists_leftInverse_of_injective hE
  exact ⟨s,R,fun Q => LinearMap.congr_fun hR Q⟩

/-- One set of sample points, chosen independently of the class ξ,
suffices for all Beltrami integrals. -/
theorem sampling_formula (j : CurveAtlas X ι) (i : ι) (x : ℂ) (r : ℝ)
    (hr : 0 < r) (hD : ball x r ⊆ (j.e i).target) :
    ∃ s : Finset (ball x r),
      (∃ R : (↥s → ℂ) →ₗ[ℂ] (quadratic j), ∀ Q : quadratic j,
        R (fun z => Q.val i z.val.val) = Q) ∧
      ∀ ξ : RealTangent j, ∃ w : ↥s → ℂ,
      ∀ Q : quadratic j, functional ξ Q = ∑ z : s, w z * Q.val i z.val.val := by
  classical
  obtain ⟨s,R,hR⟩ := reconstruct_in_disc j i x r hr hD
  refine ⟨s,⟨R,hR⟩,fun ξ => ?_⟩
  let F := (functional ξ).comp R
  let b (z : s) : ↥s → ℂ := Pi.single z (1:ℂ)
  refine ⟨fun z => F (b z),fun Q => ?_⟩
  let p : ↥s → ℂ := fun z => Q.val i z.val.val
  have he : p = ∑ z : s, p z • b z := by
    funext k
    rw [Finset.sum_apply,Finset.sum_eq_single k]
    · simp [b]
    · intro z _ hz
      simp [b,Pi.single_eq_of_ne (Ne.symm hz)]
    · simp
  calc
    functional ξ Q = F p := by
      change _ = functional ξ (R (fun z => Q.val i z.val.val))
      rw [hR]
    _ = _ := by
      rw [he,map_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [map_smul,smul_eq_mul,mul_comm]

end ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl
end
