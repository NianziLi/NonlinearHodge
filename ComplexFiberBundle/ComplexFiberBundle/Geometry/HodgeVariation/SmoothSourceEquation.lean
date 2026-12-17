import ComplexFiberBundle.Geometry.HodgeVariation.SourceWeak
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeSmoothLimit
import ComplexFiberBundle.Geometry.HodgeVariation.SourceMinimization
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeCauchyRepresentatives
import ComplexFiberBundle.Geometry.HodgeVariation.RapidGaugeSequence
import Batteries.Tactic.OpenPrivate

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} (P : HiggsData J)


namespace GaugeSource

private theorem weak_neg {U : Set ℂ} {u v : ℂ → ℂ} (h : WeakBar U u v) :
    WeakBar U (fun z => -u z) (fun z => -v z) := by
  intro φ hp hk ht
  simp only [neg_mul,← neg_add,integral_neg,h φ hp hk ht,neg_zero]

variable (η : MixedForm J) (i : ι) (S A : ℂ → L)

def forcing : GaugeIndex L → ℂ → ℂ :=
  Sum.elim (fun _ _ => 0) (fun k z => -(Module.finBasis ℂ L).coord k (η.val i z))

theorem forcing_smooth (k : GaugeIndex L) :
    ContDiffOn ℝ ∞ (forcing η i k) (j.e i).target := by
  intro z hz
  cases k with
  | inl k => exact contDiffWithinAt_const
  | inr k => exact (η.property.2.1 i z hz ((Module.finBasis ℂ L).coord k)).neg.contDiffWithinAt

open GaugeSystem (state rhs source coupling)

theorem state_equation (h : IsWeak P η i S A) (k : GaugeIndex L) :
    WeakBar (j.e i).target (state P i 0 S A k)
      (fun z => rhs P i 0 S A k z + forcing η i k z) := by
  let e := Module.finBasis ℂ L
  cases k with
  | inl k =>
    change WeakBar _ (e.coord k ∘ S) (fun z => e.coord k (A z) + 0)
    simp only [add_zero]
    exact h.1 (e.coord k)
  | inr k =>
    change WeakBar _ (fun z => e.coord k (P.dag i z (0 - A z)))
      (fun z => e.coord k (P.dag i z ⁅adjointPart P i z,0 - ⁅higgsPart P i z,S z⁆⁆) +
        -e.coord k (η.val i z))
    have ht := weak_neg (h.2 (e.coord k))
    simp only [zero_sub,lie_neg,map_neg,Function.comp_apply,term,map_add,neg_add] at ht ⊢
    exact ht

theorem smooth_limit {s a : ℕ → ℂ → L} (hs : ChartL2Limit (j.e i).target s S)
    (ha : ChartL2Limit (j.e i).target a A) (h : IsWeak P η i S A) :
    ∃ S' A' : ℂ → L, WeakSmoothOn (j.e i).target S' ∧ WeakSmoothOn (j.e i).target A' ∧
      ChartL2Limit (j.e i).target s S' ∧ ChartL2Limit (j.e i).target a A' ∧
      IsWeak P η i S' A' := by
  have hf (k : GaugeIndex L) :
      (fun z => rhs P i 0 S A k z + forcing η i k z) =ᵐ[volume.restrict (j.e i).target]
      fun z => (source P i 0 0 k z + forcing η i k z) +
        ∑ a, ((0:ℂ) * state P i 0 S A a z +
          coupling P i k a z * conj (state P i 0 S A a z)) := by
    apply Eventually.of_forall
    intro z
    simp only [zero_mul,zero_add]
    rw [GaugeSystem.rhs_eq P i 0 0 S A k z,add_right_comm]
  have hr := local_smooth_of_weakBar (j.e i).open_target
    (GaugeSystem.state_memLp P i 0 S A hs ha)
    (state_equation P η i S A h) (P := fun _ _ _ => 0)
    (G := fun k z => source P i 0 0 k z + forcing η i k z) hf
    (fun k => (GaugeSystem.source_smooth P i 0 0 k).add (forcing_smooth η i k))
    (fun _ _ => contDiffOn_const) (GaugeSystem.coupling_smooth P i)
  obtain ⟨S',A',hS',hA',hs',ha'⟩ := GaugeSystem.upgrade P i 0 S A
    (fun k => glue_smooth_representative (hr k))
  exact ⟨S',A',hS',hA',hs.congr hs',ha.congr ha',h.congr hs' ha'⟩

theorem glue_weak (s : ℕ → Sec J)
    (h : ∀ i, ∃ S A, ChartL2Limit (j.e i).target (fun n => (s n).val i) S ∧
        ChartL2Limit (j.e i).target (fun n => (gaugeD P (s n)).1.val i) A ∧
        IsWeak P η i S A) :
    ∃ (u : Sec J) (a : Bar J), ∀ i z, z ∈ (j.e i).target →
      DbarAt (fun w => P.dag i w (a.val i w)) z (term P η i (u.val i) z) := by
  have hall (k : ι) : ∃ U V : ℂ → L, WeakSmoothOn (j.e k).target U ∧
      WeakSmoothOn (j.e k).target V ∧ ChartL2Limit (j.e k).target (fun n => (s n).val k) U ∧
      ChartL2Limit (j.e k).target (fun n => (gaugeD P (s n)).1.val k) V ∧
      IsWeak P η k U V := by
    obtain ⟨U,V,hs,ha,he⟩ := h k
    exact smooth_limit P η k U V hs ha he
  choose S A hS hA hs ha he using hall
  obtain ⟨u,hu⟩ := chartLimit_glue continuous_const s S hs hS
  obtain ⟨a,hb⟩ := chartLimit_glue continuous_star (fun n => (gaugeD P (s n)).1) A ha hA
  refine ⟨u,a,?_⟩
  intro i
  have h₁ : S i =ᵐ[volume.restrict (j.e i).target] u.val i :=
    (ae_restrict_mem (j.e i).open_target.measurableSet).mono fun z hz => (hu i z hz).symm
  have h₂ : A i =ᵐ[volume.restrict (j.e i).target] a.val i :=
    (ae_restrict_mem (j.e i).open_target.measurableSet).mono fun z hz => (hb i z hz).symm
  exact ((he i).congr h₁ h₂).classical (WeakSmoothOn.form i u) (WeakSmoothOn.form i a)

end GaugeSource
end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} (P : HiggsData J)


open private rapid_root from ComplexFiberBundle.Geometry.HodgeVariation.RapidGaugeSequence

theorem source_minimizing [CompactSpace X] [T2Space X] (η : MixedForm J)
    (h : ∃ C : ℝ, ∀ s, sourceTerm P η s ^ 2 ≤ C * gaugePair P (gaugeD P s) (gaugeD P s)) :
    ∃ t : ℕ → Sec J,
      (∀ i, ∃ S A : ℂ → L, ChartL2Limit (j.e i).target (fun n => (t n).val i) S ∧
        ChartL2Limit (j.e i).target (fun n => (gaugeD P (t n)).1.val i) A) ∧
      ∀ u, Tendsto (fun n => gaugePair P (gaugeD P u) (gaugeD P (t n)) +
        sourceTerm P η u) atTop (𝓝 0) := by
  obtain ⟨s,hs,hv⟩ := (gaugePair_positive P).minimize_source (gaugeD P)
    (sourceTerm P η) (sourceTerm_add P η) (sourceTerm_real P η) h
  suffices hd : ∀ i K, IsCompact K → K ⊆ (j.e i).target → ∀ r, ∃ C : ℝ, 0 < C ∧
      ∀ n, lpNorm (fun z => (Module.finBasis ℂ L).coord r
        ((gaugeD P (s (n+1)-s n)).1.val i z)) 2 (volume.restrict K) ≤ C * ((1/2:ℝ)^n)^2 ∧
      lpNorm (fun z => (Module.finBasis ℂ L).coord r
        ((gaugeD P (s (n+1)-s n)).2.val i z)) 2 (volume.restrict K) ≤ C * ((1/2:ℝ)^n)^2 by
    obtain ⟨t,ht,hl⟩ := cauchy_representatives P s hd
    refine ⟨t,hl,fun u => ?_⟩
    simp_rw [ht]
    exact hv u
  intro i K hK hk r
  obtain ⟨C,hC,h⟩ := gaugeCoordinateNorm P i K hK hk
  refine ⟨Real.sqrt (4*C),by positivity,?_⟩
  intro n
  obtain ⟨ha,hb⟩ := h (gaugeD P (s (n+1)-s n)) r
  have he := mul_le_mul_of_nonneg_left (hs (n+1) n) hC.le
  exact ⟨rapid_root C hC n _ (ha.trans he),rapid_root C hC n _ (hb.trans he)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} (P : HiggsData J)


theorem solve_from_source [CompactSpace X] [T2Space X] (η : MixedForm J)
    (h : ∃ C : ℝ, ∀ s, sourceTerm P η s ^ 2 ≤ C * gaugePair P (gaugeD P s) (gaugeD P s)) :
    ∃ (b : Bar J) (p : Hol J), ∀ i z, z ∈ (j.e i).target →
      DbarAt (p.val i) z (⁅higgsPart P i z,b.val i z⁆ + η.val i z) := by
  obtain ⟨t,hl,hv⟩ := source_minimizing P η h
  have he (i : ι) : ∃ S A, ChartL2Limit (j.e i).target (fun n => (t n).val i) S ∧
      ChartL2Limit (j.e i).target (fun n => (gaugeD P (t n)).1.val i) A ∧
      GaugeSource.IsWeak P η i S A := by
    obtain ⟨S,A,hs,ha⟩ := hl i
    exact ⟨S,A,hs,ha,GaugeSource.isWeak_of_variations P η i S A t hs ha hv⟩
  obtain ⟨u,a,hu⟩ := GaugeSource.glue_weak P η t he
  let p : Hol J := ⟨_,dag_mem P a (r' := id) fun z => star_star z⟩
  let b : Bar J := -⟨_,dag_mem P (gaugeD P u).2 (r' := star) fun _ => rfl⟩
  refine ⟨b,p,?_⟩
  intro i z hz
  change DbarAt (fun w => P.dag i w (a.val i w)) z
    (⁅higgsPart P i z,-P.dag i z ((gaugeD P u).2.val i z)⁆ + η.val i z)
  have h₀ := hu i z hz
  rw [GaugeSource.term,dag_bracket P i z hz,adjointPart,dag_square] at h₀
  rw [gaugeD_bracket,lie_neg,lie_skew]
  exact h₀

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end

