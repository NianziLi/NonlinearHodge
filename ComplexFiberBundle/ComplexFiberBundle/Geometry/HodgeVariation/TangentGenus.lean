import ComplexFiberBundle.Geometry.HodgeVariation.TangentCompact
import ComplexFiberBundle.Geometry.HodgeVariation.FiniteBeltramiBase
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCurveIsomorphismRigidity
import ComplexFiberBundle.Geometry.HodgeVariation.NoInfinitesimalAutomorphisms
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Topology Set
open scoped Manifold
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation
open SurfaceMarking JointDolbeault.BaseDisk
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]

/-- A holomorphic tangent field on a compact curve of genus at least two
vanishes in every chart of the given atlas. -/
theorem SmoothKernel.tangent_zero (j : CurveAtlas X ι) {g : ℕ} (hg : HasGenus X g) (h2 : 2 ≤ g)
    (V : TangentField j) (hv : ∀ i z, z ∈ (j.e i).target → ScalarBar (V.v i) z 0) :
    ∀ i z, z ∈ (j.e i).target → V.v i z = 0 := by
  let _ : ChartedSpace ℂ X := model j
  let _ : ConnectedSpace X := hg.1
  have hgen := geometricGenusOfSurfaceGenus (complex j) hg h2
  let f (i x : X) := V.v (pick j i) (chartAt ℂ i x)
  have hf : MarkedOrbit.HolomorphicField f := by
    constructor
    · intro i x hx
      let e := chartAt ℂ i
      have ha : DifferentiableOn ℂ (V.v (pick j i)) e.target :=
        fun z hz => (hv _ z hz).hol.differentiableWithinAt
      apply (ha.analyticOnNhd e.open_target _ (e.map_source hx)).congr
      filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz
      exact congrArg (V.v (pick j i)) (e.right_inv hz).symm
    · intro i k x hi hk
      exact V.law (pick j i) (pick j k) x hi hk
  intro i z hz
  let x := (j.e i).symm z
  have hx : x ∈ (j.e i).source := (j.e i).map_target hz
  have e := MarkedOrbit.field_zero hgen hf x x (mem_chart_source ℂ x)
  have h := V.law (pick j x) i x (mem_chart_source ℂ x) hx
  rw [show V.v (pick j x) (j.e (pick j x) x) = 0 from e,mul_zero,
    show j.e i x = z from (j.e i).right_inv hz] at h
  exact h.symm

namespace SmoothKernel
open MeasureTheory

/-- The topological genus assumption already gives compactness for the
smooth tangent Dolbeault equation. -/
theorem tangent_compact_of_genus {j : CurveAtlas X ι} {g : ℕ}
    (hg : HasGenus X g) (h2 : 2 ≤ g)
    (v : ℕ → TangentField j) (m : ℕ → BeltramiRep j) (μ : BeltramiRep j)
    (hd : ∀ n i z, z ∈ (j.e i).target → ScalarBar ((v n).v i) z ((m n).v i z))
    (hc : ∀ i K, IsCompact K → K ⊆ (j.e i).target →
      Tendsto (fun n => lpNorm ((m n).v i - μ.v i) 2 (volume.restrict K)) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (V : TangentField j), StrictMono σ ∧
      (∀ i z, z ∈ (j.e i).target → ScalarBar (V.v i) z (μ.v i z)) ∧
      ∀ i K, IsCompact K → K ⊆ (j.e i).target →
        Tendsto (fun n => lpNorm ((v (σ n)).v i - V.v i) 2 (volume.restrict K)) atTop (𝓝 0) :=
  tangent_compact (tangent_zero j hg h2) v m μ hd hc

end SmoothKernel

namespace JointDolbeault
open LieAlgebra RotateSemiharmonicLift
open private chernZero from ComplexFiberBundle.Geometry.HodgeVariation.OppositeBaseHarmonicAverage

variable {j : CurveAtlas X ι} {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

private theorem fixedGauge_genus (P : HiggsData J) {g : ℕ} (hg : HasGenus X g) (h2 : 2 ≤ g)
    {r : cycles P.H} (h : IsJointGauge P (fixedCycle P r)) : r ∈ gauges P.H := by
  obtain ⟨V, s, h⟩ := h
  have hv : ∀ i z, z ∈ (j.e i).target → ScalarBar (V.v i) z 0 :=
    fun i z hz => (h i z hz).1
  have hzero := SmoothKernel.tangent_zero j hg h2 V hv
  refine ⟨s.val, s.property, ?_, ?_⟩
  · intro i z hz
    have hd := (h i z hz).2.1
    change DbarAt (s.val i) z (r.val.1 i z -
      ⁅adjointPart P i z, V.v i z • higgsPart P i z⁆) at hd
    rw [hzero i z hz, zero_smul, lie_zero, sub_zero] at hd
    exact hd
  · intro i z
    by_cases hz : z ∈ (j.e i).target
    · have he : (fun w => V.v i w • higgsPart P i w) = fun _ => (0 : L) := by
        funext w
        by_cases hw : w ∈ (j.e i).target
        · rw [hzero i w hw, zero_smul]
        · rw [higgsPart, P.H.off i w hw, smul_zero, smul_zero]
      have hp := (h i z hz).2.2
      change ChernAt P i (fun w => V.v i w • higgsPart P i w) z
        (r.val.2 i z - ⁅higgsPart P i z, s.val i z⁆) at hp
      rw [he, chernZero, sub_eq_zero, higgsPart, smul_lie] at hp
      exact hp
    · rw [r.property.2.1.1 i z hz, P.H.off i z hz, zero_lie, smul_zero]

/-- The fixed-curve inclusion is injective under the topological genus bound. -/
theorem includeFiber_injective_of_genus (C : HitchinConnection P D)
    {g : ℕ} (hg : HasGenus X g) (h2 : 2 ≤ g) : Function.Injective (includeFiber C) := by
  intro a b hab
  have h : fiberMap P a = fiberMap P b := (tangentCoordinates C).symm.injective hab
  obtain ⟨r, rfl⟩ := (gauges P.H).mkQ_surjective a
  obtain ⟨s, rfl⟩ := (gauges P.H).mkQ_surjective b
  rw [fiberMap_mk, fiberMap_mk, sameClass_iff, ← map_sub] at h
  have hk : r-s ∈ LinearMap.ker (gauges P.H).mkQ := by
    rw [Submodule.ker_mkQ]
    exact fixedGauge_genus P hg h2 h
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hk
  exact hk

end JointDolbeault
end ComplexFiberBundle.Geometry.HodgeVariation
end
