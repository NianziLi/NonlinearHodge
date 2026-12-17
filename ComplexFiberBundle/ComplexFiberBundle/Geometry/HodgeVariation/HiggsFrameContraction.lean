import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameGauge
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.Energy.HiggsJets
namespace ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameJets

set_option maxHeartbeats 2400000

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {X ι Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : CurveAtlas X ι} {C : GroupFrame G L n} {P : Principal C j Y}
  {H : FixedPair P}

open LieAlgebra
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

variable [T2Space X] [CompactSpace X]

theorem FrameJet.mixed_at (J : FrameJet H)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    (mixed H J.tangent).val i z = killingForm ℂ L (H.phi i z) (J.ψ i z) := by
  let A := Classical.choice J.has_resolution
  rw [J.tangent_eq A,mixed_cycle]
  have hv := A.velocity_at _ i ((j.e i).map_target hz)
  rw [(j.e i).right_inv hz] at hv
  change killingForm ℂ L (A.sectionVelocity i z) (H.phi i z) = _
  rw [hv,map_add,LinearMap.add_apply,killing_bracket,add_zero,killingSwap]

theorem FrameJet.mixed_eq (J : FrameJet H) (q : quadratic j)
    (h : ∀ i z, z ∈ (j.e i).target →
      q.val i z = killingForm ℂ L (H.phi i z) (J.ψ i z)) :
    mixed H J.tangent = q := by
  apply Subtype.ext
  funext i z
  by_cases hz : z ∈ (j.e i).target
  · exact (J.mixed_at i z hz).trans (h i z hz).symm
  · rw [q.property.1 i z hz,(mixed H J.tangent).property.1 i z hz]

/-- The true vertical tangent represented by the Čech data pairs with
the normalized Θ by half the Beltrami integral of the mixed term. -/
theorem FrameJet.contraction (J : FrameJet H) (q : quadratic j)
    (h : ∀ i z, z ∈ (j.e i).target →
      q.val i z = killingForm ℂ L (H.phi i z) (J.ψ i z))
    (ξ : RealTangent j) :
    omegaB H (thetaClass H ξ) J.tangent = (1/2 : ℂ) * functional ξ q := by
  rw [(hamiltonianHiggsVectorField.{0,_,_,_,_,_} ξ H).1,differential_eq,J.mixed_eq q h]

theorem frameJetDescent (J : FrameJet H) :
    Nonempty (Resolution J) ∧
    (∀ (A : Resolution J), J.tangent = tangentOf A.cycle ∧
      A.cycle.val.1 = dZero P A.a ∧
      ∀ i z, z ∈ (j.e i).target →
        A.cycle.val.2 i z = J.ψ i z + ⁅H.phi i z,A.a i z⁆) ∧
    (∀ (K : FrameJet H), Reframing J K →
      J.tangent = K.tangent ∧ ∀ A : Resolution J, ∀ B : Resolution K,
        Homologous A.cycle B.cycle) ∧
    ∃! q : quadratic j,
      (∀ i z, z ∈ (j.e i).target →
        q.val i z = killingForm ℂ L (H.phi i z) (J.ψ i z)) ∧
      ∀ ξ : RealTangent j,
        omegaB H (thetaClass H ξ) J.tangent = (1/2 : ℂ) * functional ξ q := by
  refine ⟨J.has_resolution,?_,fun K T => ⟨T.independent,T.homologous⟩,
    mixed H J.tangent,⟨J.mixed_at,J.contraction _ J.mixed_at⟩,?_⟩
  · intro A
    refine ⟨J.tangent_eq A,rfl,?_⟩
    intro i z hz
    have h := A.velocity_at _ i ((j.e i).map_target hz)
    rw [(j.e i).right_inv hz] at h
    exact h
  · intro q hq
    exact (J.mixed_eq q hq.1).symm

end ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameJets
end
