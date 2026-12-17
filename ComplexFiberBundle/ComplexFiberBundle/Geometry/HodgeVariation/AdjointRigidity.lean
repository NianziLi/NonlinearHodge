import ComplexFiberBundle.Geometry.HodgeVariation.AdjointCompactReduction
import ComplexFiberBundle.Geometry.HodgeVariation.ParallelIntertwiner
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

open LinearizedHodge

variable [T2Space X] [CompactSpace X]
    {A : ι → ℂ → Module.End ℂ L}

/-- The pointwise adjoint action of a harmonic stabilizer in holomorphic
frames. The section need only be defined on the chart domains. -/
structure MetricStabilizer (P : HiggsData J) (A : ι → ℂ → Module.End ℂ L) : Prop
    extends HolIntertwiner P A where
  bij : ∀ i z, z ∈ (j.e i).target → Function.Bijective (A i z)
  bracket : ∀ i z, z ∈ (j.e i).target → ∀ u v, A i z ⁅u,v⁆ = ⁅A i z u,A i z v⁆
  fixed : ∀ i z, z ∈ (j.e i).target → A i z (higgsPart P i z) = higgsPart P i z
  pair : ∀ i z, z ∈ (j.e i).target → ∀ u v,
    P.reduction.pair (A i z u) (A i z v) = P.reduction.pair u v
  dagger : ∀ i z, z ∈ (j.e i).target → ∀ u,
    A i z (P.dag i z u) = P.dag i z (A i z u)

theorem HolIntertwiner.rigid (h : HolIntertwiner P A) (C : HitchinConnection P D)
    (hst : ∀ s : Sec J, gaugeD P s = 0 → s = 0)
    (he : ∀ i z, z ∈ (j.e i).target →
      Function.Bijective (A i z) ∧ ∀ u v, A i z ⁅u,v⁆ = ⁅A i z u,A i z v⁆) :
    MetricStabilizer P A := by
  refine ⟨h,fun i z hz => (he i z hz).1,fun i z hz => (he i z hz).2,?_,?_,?_⟩
  · exact fun i z hz => automorphism_higgs C h hz (he i z hz).1 (he i z hz).2
  · intro i z hz
    exact automorphism_pair C (LinearEquiv.ofBijective _ (he i z hz).1) (he i z hz).2
  · intro i z hz
    have ha := h.adjoint C
    exact automorphism_dag C hz (fiberAdjoint_spec P i z (A i z))
      (trace_obstruction hst h ha i z hz) (he i z hz).1 (he i z hz).2

/-- A nonzero holomorphic limit cannot result from a normalization tending
to zero. The hypotheses concern genuine Lie isomorphisms only eventually
at each point. No irreducibility of the adjoint representation is needed. -/
theorem HolIntertwiner.unscaled (h : HolIntertwiner P A) (C : HitchinConnection P D)
    (hst : ∀ s : Sec J, gaugeD P s = 0 → s = 0)
    {R : ℕ → ι → ℂ → Module.End ℂ L}
    (he : ∀ i z, z ∈ (j.e i).target → ∀ᶠ n in atTop,
      Function.Bijective (R n i z) ∧ ∀ u v, R n i z ⁅u,v⁆ = ⁅R n i z u,R n i z v⁆)
    {r : ℕ → ℂ} (hr : Tendsto r atTop (𝓝 0))
    (hl : ∀ i z, z ∈ (j.e i).target → ∀ u : L, ∀ l : L →ₗ[ℂ] ℂ,
      Tendsto (fun n => r n * l (R n i z u)) atTop (𝓝 (l (A i z u)))) :
    ∀ i z, z ∈ (j.e i).target → A i z = 0 := by
  intro i z hz
  have h' (u : L) : CoordLimit (fun n => (r n • R n i z) u) (A i z u) := by
    intro l
    simpa only [LinearMap.smul_apply,map_smul,smul_eq_mul] using hl i z hz u l
  obtain ⟨hc,hn⟩ := null_limit C hr h' (he i z hz)
  exact no_degenerate_limit C hz (fiberAdjoint_spec P i z (A i z))
    (trace_obstruction hst h (h.adjoint C) i z hz) hc hn

theorem HolIntertwiner.limit_stabilizer (h : HolIntertwiner P A) (C : HitchinConnection P D)
    (hst : ∀ s : Sec J, gaugeD P s = 0 → s = 0)
    {R : ℕ → ι → ℂ → Module.End ℂ L}
    (he : ∀ i z, z ∈ (j.e i).target → ∀ᶠ n in atTop,
      Function.Bijective (R n i z) ∧ ∀ u v, R n i z ⁅u,v⁆ = ⁅R n i z u,R n i z v⁆)
    (hl : ∀ i z, z ∈ (j.e i).target → ∀ u : L, ∀ l : L →ₗ[ℂ] ℂ,
      Tendsto (fun n => l (R n i z u)) atTop (𝓝 (l (A i z u)))) :
    MetricStabilizer P A := by
  apply h.rigid C hst
  intro i z hz
  have h' (u : L) : CoordLimit (fun n => R n i z u) (A i z u) := hl i z hz u
  obtain ⟨hi,hb,_⟩ := lie_limit C h' (he i z hz)
  exact ⟨hi,hb⟩

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
