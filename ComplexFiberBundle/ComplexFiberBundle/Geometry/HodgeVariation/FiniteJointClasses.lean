import ComplexFiberBundle.Geometry.HodgeVariation.CompactJointRows
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicZeroth
import ComplexFiberBundle.Geometry.HodgeVariation.DiskArrayDomains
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


variable {D : PrincipalJet J}

/-- A fixed scalar first-order condition on the curve component.
For the harmonic gauge its coefficient is determined by the
chosen metric on the curve. -/
def gaugedTriples (P : HiggsData J) (lam : ι → ℂ → ℂ) :
    Submodule ℂ (semiharmonicTriples P) where
  carrier := {s | base_condition s lam}
  zero_mem' := by
    intro i z hz
    change ScalarBar (fun _ => star (0 : ℂ)) z (star (lam i z * 0))
    simp only [mul_zero,star_zero]
    exact ScalarBar.fixed z 0
  add_mem' := by
    intro s t hs ht i z hz
    change ScalarBar (fun w => star (s.val.1 i w + t.val.1 i w)) z
      (star (lam i z * (s.val.1 i z + t.val.1 i z)))
    simp only [star_add,mul_add]
    exact (hs i z hz).add (ht i z hz)
  smul_mem' := by
    intro c s hs i z hz
    change ScalarBar (fun w => star (c * s.val.1 i w)) z
      (star (lam i z * (c * s.val.1 i z)))
    rw [mul_left_comm (lam i z) c]
    simp only [star_mul']
    simpa only [star_mul'] using (hs i z hz).scale (star c)

theorem finite_joint_classes [CompactSpace X] (M : HitchinConnection P D)
    (lam : ι → ℂ → ℂ) (hlam : ∀ i, ContinuousOn (lam i) (j.e i).target)
    (hs : ∀ y : JointTangent P, ∃ s, base_condition s lam ∧ jointClass P s = y) :
    FiniteDimensional ℂ (JointTangent P) := by
  let U := gaugedTriples P lam
  let π := (jointClass P).comp U.subtype
  have hp : Function.Surjective π := by
    intro y
    obtain ⟨s,h,he⟩ := hs y
    exact ⟨⟨s,h⟩,he⟩
  obtain ⟨b,hb⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  obtain ⟨k,i,W,μ,hW,_,_,hD,hw,hc⟩ := OrbitDefect.CompactJet.compact_domains j
  let _ : ∀ a, CompactSpace (W a) := hW
  let β := U.subtype.comp b
  apply finite_classes_of_first_bound i hw hc (fun a => (hD a).1) β
    (fun y => DFunLike.congr_fun hb y)
  intro k A ha hk B
  obtain ⟨C,hC⟩ := compact_zeroth M lam hlam k A ha hk B
  refine ⟨C,?_⟩
  intro y z hz hu
  have hv : base_condition (β y) lam := (b y).property
  obtain ⟨h₁,h₂⟩ := hC (β y) hv z hz hu
  exact ⟨⟨_,hv k z (hk hz),by rw [norm_star]; exact h₁⟩,h₂⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
