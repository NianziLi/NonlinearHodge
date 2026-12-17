import ComplexFiberBundle.Geometry.HodgeVariation.LinearJointMeasurements
import ComplexFiberBundle.Geometry.HodgeVariation.MeasuredDecay
import ComplexFiberBundle.Geometry.HodgeVariation.ChartCoverDecay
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
    [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


namespace Coordinates
open CompactJet MeasureTheory
variable (C : Coordinates A H e D) (M : HitchinConnection P D)


open LinearizedHodge SmoothKernel
open private chartSmooth from ComplexFiberBundle.Geometry.HodgeVariation.LinearJointMeasurements

def rawRead (m : BeltramiRep j) (b : Bar J) (p : Hol J) (i : ι) (z : ℂ) : (ℂ × Z) × Z :=
  ((m.v i z,C.τ.symm (b.val i z - m.v i z • M.A i z)),C.τ.symm (p.val i z))

theorem raw_continuous (m : BeltramiRep j) (b : Bar J) (p : Hol J) (i : ι) :
    ContinuousOn (C.rawRead M m b p i) (j.e i).target := by
  intro z hz
  have h (l : L →ₗ[ℂ] ℂ) :
      ContDiffAt ℝ ∞ (fun w => l (b.val i w - m.v i w • M.A i w)) z := by
    simp only [map_sub,map_smul,smul_eq_mul]
    exact (b.property.2.1 i z hz l).sub ((m.smooth i z hz).mul (M.smooth i z hz l))
  exact (((m.smooth i z hz).prodMk (chartSmooth C h)).prodMk
    (chartSmooth C (p.property.2.1 i z hz))).continuousAt.continuousWithinAt

theorem read_decay {α : Type} [Fintype α] {W : α → Set ℂ} {μ : ∀ a, Measure (W a)} {n : ℕ}
    (i : α → ι) (hm : ∀ a, DiskArea (μ a)) (hw : ∀ a, W a ⊆ (j.e (i a)).target)
    (hc : ∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a))
    (m : ℕ → BeltramiRep j) (b : ℕ → Bar J) (p : ℕ → Hol J)
    (v : BeltramiRep j) (a : Bar J) (q : Hol J)
    {x : ℕ → FullArray Z μ n} {y : FullArray Z μ n} (h : Tendsto x atTop (𝓝 y))
    (hx : ∀ r, FullRows i (x r) (C.rawRead M (m r) (b r) (p r)))
    (hy : FullRows i y (C.rawRead M v a q)) :
    (∀ k K, IsCompact K → K ⊆ (j.e k).target →
      Tendsto (fun r => lpNorm ((m r).v k - v.v k) 2 (volume.restrict K)) atTop (𝓝 0)) ∧
    (∀ k K, IsCompact K → K ⊆ (j.e k).target → ∀ l : L →ₗ[ℂ] ℂ,
      Vanishing K (fun r z => l ((b r).val k z - a.val k z))) ∧
    (∀ k K, IsCompact K → K ⊆ (j.e k).target → ∀ l : L →ₗ[ℂ] ℂ,
      Vanishing K (fun r z => l ((p r).val k z - q.val k z))) := by
  have hW (c) : IsCompact (W c) := by
    obtain ⟨u,r,_,e⟩ := (hm c).1
    rw [e]
    exact isCompact_closedBall _ _
  have hread (c) := measured_decay i hm h hx hy c
    (fun r => (C.raw_continuous M (m r) (b r) (p r) _).mono (hw c))
    ((C.raw_continuous M v a q _).mono (hw c))
  let π := LinearMap.fst ℂ (ℂ × Z) Z
  have hμ (c) : Vanishing (W c) (fun r => (m r).v (i c) - v.v (i c)) :=
    hread c ((LinearMap.fst ℂ ℂ Z).comp π)
  refine ⟨fun k K hK hk => (beltrami_on_cover i W hW hc m v hμ k K hK hk).2,?_,?_⟩
  · apply form_on_cover i W hW hc continuous_star
    intro c l
    let t := i c
    have ha : ContinuousOn (fun z => l (M.A t z)) (W c) :=
      fun z hz => (M.smooth t z (hw c hz) l).continuousAt.continuousWithinAt
    have hb := hread c ((l.comp C.τ.toLinearMap).comp ((LinearMap.snd ℂ ℂ Z).comp π))
    apply (hb.add ((hμ c).mul (hW c) ha) (hW c)).congr (hW c)
    intro r z _
    change l (C.τ (C.τ.symm ((b r).val t z - (m r).v t z • M.A t z) -
      C.τ.symm (a.val t z - v.v t z • M.A t z))) +
      ((m r).v t z - v.v t z) * l (M.A t z) = l ((b r).val t z - a.val t z)
    simp only [map_sub,map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul]
    ring
  · apply form_on_cover i W hW hc continuous_id
    intro c l
    have hp := hread c ((l.comp C.τ.toLinearMap).comp (LinearMap.snd ℂ (ℂ × Z) Z))
    apply hp.congr (hW c)
    intro r z _
    change l (C.τ (C.τ.symm ((p r).val (i c) z) - C.τ.symm (q.val (i c) z))) = _
    rw [map_sub,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
