import ComplexFiberBundle.Geometry.HodgeVariation.GaugeSobolevInverse
import ComplexFiberBundle.Geometry.HodgeVariation.BoundedAdjointSections

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L}

/-- If the infinitesimal stabilizer vanishes, bounded gauge velocities
through order k control their own parameters through order k+1. -/
theorem gauge_jets [CompactSpace X] (P : HiggsData J)
    (h : ∀ s : Sec J, gaugeD P s = 0 → s = 0) (k : ℕ) (s : ℕ → Sec J)
    (hb : ∀ i, ScalarJets (j.e i).target k (fun n => (gaugeD P (s n)).1.val i))
    (hp : ∀ i, ScalarJets (j.e i).target k (fun n => (gaugeD P (s n)).2.val i)) :
    ∀ i, ScalarJets (j.e i).target (k+1) (fun n => (s n).val i) := by
  obtain ⟨t,ht,hb'⟩ := SmoothKernel.bounded_sections P s (fun n => (gaugeD P (s n)).1)
    (fun n => gaugeD_bar P (s n)) (by
      intro i K hK hi l
      let e := Module.finBasis ℂ L
      obtain ⟨B,hB⟩ := (hb i (e.coord l)).order_zero K hK hi
      obtain ⟨C,hC⟩ := (hp i (e.coord l)).order_zero K hK hi
      refine ⟨max B C,fun n => ⟨(hB n).trans (le_max_left _ _),?_⟩⟩
      simp only [← gaugeD_bracket]
      exact (hC n).trans (le_max_right _ _))
  have he : t = s := by
    funext n
    apply sub_eq_zero.mp
    apply h
    rw [map_sub,SmoothKernel.gauge_eq_of_test P _ _ (ht n),sub_self]
  rw [he] at hb'
  intro i
  suffices hs : ∀ m : ℕ, m ≤ k+1 →
      ScalarJets (j.e i).target m (fun n => (s n).val i) from hs _ le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    refine ScalarJets.of_basis (j.e i).open_target (fun l => JetBound.of_order_zero ?_ ?_)
    · exact fun n z hz => (s n).property.2.1 i z hz _
    exact fun K hK hi => hb' i K hK hi l
  | succ m ih =>
    intro hm
    exact (ih (Nat.le_of_succ_le hm)).raise ((hb i).mono (Nat.le_of_succ_le_succ hm))
      (j.e i).open_target (fun n => gaugeD_bar P (s n) i)

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
