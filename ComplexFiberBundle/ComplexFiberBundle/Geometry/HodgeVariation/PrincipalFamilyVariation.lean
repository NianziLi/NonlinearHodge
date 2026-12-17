import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalVelocityCycles

noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
open TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


namespace Coordinates
open ProductChart

variable {m : ℕ} {κ : Type*} {M : Charts S (Fin 2 → ℝ) κ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set (Fin m → ℂ)} {b : Fin m → ℂ}
    {K : ν → (Fin m → ℂ) × (ℂ × Z) → (Fin m → ℂ) →L[ℝ] (ℂ × Z)}
    {R : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] (ℂ × Z)}
    {θ : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] Z}
    (C : Coordinates A H e D) (pr : Principal A M H) (hg : ComplexSemisimple H e)
    (h : HolomorphicPair A F U K R θ)
    (ha : HolomorphicAction F A H U K R θ) (hp : PrincipalHiggs A H e U θ)
    (hb : b ∈ U) (hn : C.Normal P (fixedTensorAt R θ b))


variable (hf : C.UnitFrames)


variable [CompactSpace S] [T2Space Q] (N : HitchinConnection P D)

include pr hg h ha hp hb hn hf in
/-- In unit frame coordinates the genuine derivatives of the family
give a complex-linear map to the joint deformation quotient. Its value
is independent of all infinitesimal principal pullbacks. -/
theorem family_variation :
    ∃ d : (Fin m → ℂ) →ₗ[ℂ] JointTangent P, ∀ v,
      (∃ a : FrameDeformation P D, C.Reads P (speed A R θ b v) a) ∧
      ∀ (w : Values A Z) (a : FrameDeformation P D), C.Reads P w a →
        w - speed A R θ b v ∈ LinearMap.range (fixedOrbit A (fixedTensorAt R θ b)) →
        tangentCoordinates N (jetClass N a) = d v := by
  choose f hf' using C.deformation pr hg h ha hp hb hn hf
  let s := fun v => readJet N (f v)
  let d := fun v => (jointGauges P).mkQ (s v)
  have he (v) : C.ReadsCycle N (speed A R θ b v) (s v) :=
    (C.readsCycle_iff N).mpr (hf' v)
  have add (v w) : d (v + w) = d v + d w := by
    dsimp only [d]
    rw [← map_add]
    apply C.cycle_class hg hn N (he (v + w)) (C.cycle_add N (he v) (he w))
    rw [map_add,sub_self]
    exact Submodule.zero_mem _
  have scale (c : ℝ) (v) : d ((c : ℂ) • v) = (c : ℂ) • d v := by
    dsimp only [d]
    rw [← map_smul]
    have e : C.ReadsCycle N (c • speed A R θ b v) ((c : ℂ) • s v) := by
      apply C.cycle_scale N (he v)
      intro i z hz u
      rw [Complex.coe_smul]
      rfl
    apply C.cycle_class hg hn N (he _) e
    rw [Complex.coe_smul,map_smul,sub_self]
    exact Submodule.zero_mem _
  have rot (v) : d (Complex.I • v) = Complex.I • d v := by
    dsimp only [d]
    rw [← map_smul]
    have e : C.ReadsCycle N (fixedI A (fixedTensorAt R θ b) (speed A R θ b v))
        (Complex.I • s v) := by
      apply C.cycle_scale N (he v)
      intro i z hz u
      exact Prod.ext ((hn.complex i z hz).self_of_nhds _) rfl
    symm
    apply C.cycle_class hg hn N e (he _)
    rw [fixedOrbit_eq h hb]
    exact ⟨_,TensorJet.defect_eq h hb v⟩
  have mul (c : ℂ) (v) : d (c • v) = c • d v := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul,mul_smul,add,scale,scale,rot,← mul_smul,← add_smul,Complex.re_add_im]
  refine ⟨⟨⟨d,add⟩,mul⟩,fun v => ⟨⟨f v,hf' v⟩,?_⟩⟩
  intro w a hw ho
  exact congrArg (tangentCoordinates N) (C.same_class hg hn N hw (hf' v) ho)

end Coordinates

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
