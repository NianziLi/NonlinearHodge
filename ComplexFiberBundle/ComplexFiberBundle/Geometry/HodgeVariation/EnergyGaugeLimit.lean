import ComplexFiberBundle.Geometry.HodgeVariation.StrongGaugeLimit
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


open private rapid_root from ComplexFiberBundle.Geometry.HodgeVariation.RapidGaugeSequence

omit [FiniteDimensional ℂ L] in
theorem ChartL2Limit.comp {U : Set ℂ} {s : ℕ → ℂ → L} {S : ℂ → L}
    (h : ChartL2Limit U s S) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    ChartL2Limit U (s ∘ σ) S := by
  intro K hk hi l
  exact ⟨(h K hk hi l).1,(h K hk hi l).2.comp hσ⟩

theorem gauge_limit_of_energy [CompactSpace X] [T2Space X]
    (s : ℕ → Sec J) (b : Bar J) (p : Hol J)
    (hb : ∀ i, ChartL2Limit (j.e i).target (fun n => (gaugeD P (s n)).1.val i) (b.val i))
    (hp : ∀ i, ChartL2Limit (j.e i).target (fun n => (gaugeD P (s n)).2.val i) (p.val i))
    (he : Tendsto (fun n => gaugePair P (gaugeD P (s n) - (b,p)) (gaugeD P (s n) - (b,p)))
      atTop (𝓝 0)) : ∃ u : Sec J, gaugeD P u = (b,p) := by
  let D := gaugeD P
  let R := fun n => D (s n) - (b,p)
  have h (n : ℕ) : ∃ m, n ≤ m ∧ gaugePair P (R m) (R m) ≤ ((1/2:ℝ)^n)^4 := by
    have ht := he.eventually (gt_mem_nhds (show (0:ℝ) < ((1/2:ℝ)^n)^4 by positivity))
    obtain ⟨m,hm,hm'⟩ := ((eventually_ge_atTop n).and ht).exists
    exact ⟨m,hm,hm'.le⟩
  choose σ hσ hE using h
  have hσ' : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
  let r := s ∘ σ
  have hh (n m : ℕ) : gaugePair P (D (r n - r m)) (D (r n - r m)) ≤
      2 * (((1/2:ℝ)^n)^4 + ((1/2:ℝ)^m)^4) := by
    have ha : D (r n - r m) = R (σ n) - R (σ m) := by
      simp only [r,Function.comp_apply,R,map_sub]
      abel
    rw [ha]
    have hb' := (gaugePair_positive P).parallelogram (R (σ n)) (R (σ m))
    have h₀ := gaugePair_nonneg P ((2:ℂ)⁻¹ • (R (σ n) + R (σ m)))
    linarith only [hb',h₀,hE n,hE m]
  have hd (i : ι) (K : Set ℂ) (hK : IsCompact K) (hk : K ⊆ (j.e i).target)
      (k : Fin (Module.finrank ℂ L)) : ∃ C : ℝ, 0 < C ∧
      ∀ n, lpNorm (fun z => (Module.finBasis ℂ L).coord k
        ((gaugeD P (r (n+1)-r n)).1.val i z)) 2 (volume.restrict K) ≤ C * ((1/2:ℝ)^n)^2 ∧
      lpNorm (fun z => (Module.finBasis ℂ L).coord k
        ((gaugeD P (r (n+1)-r n)).2.val i z)) 2 (volume.restrict K) ≤ C * ((1/2:ℝ)^n)^2 := by
    obtain ⟨C,hC,hc⟩ := gaugeCoordinateNorm P i K hK hk
    refine ⟨Real.sqrt (4*C),by positivity,?_⟩
    intro n
    obtain ⟨ha,hb'⟩ := hc (gaugeD P (r (n+1)-r n)) k
    have hu := mul_le_mul_of_nonneg_left (hh (n+1) n) hC.le
    exact ⟨rapid_root C hC n _ (ha.trans hu),rapid_root C hC n _ (hb'.trans hu)⟩
  obtain ⟨t,ht,hl⟩ := cauchy_representatives P r hd
  refine gauge_limit_with_sections P t b p ?_ ?_ ?_
  · intro i
    obtain ⟨S,_,hS,_⟩ := hl i
    exact ⟨S,hS⟩
  · intro i
    simp_rw [ht]
    exact (hb i).comp hσ'
  · intro i
    simp_rw [ht]
    exact (hp i).comp hσ'

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end