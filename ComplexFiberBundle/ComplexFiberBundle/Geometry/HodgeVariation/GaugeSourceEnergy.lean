import ComplexFiberBundle.Geometry.HodgeVariation.SmoothHiggsSurjection
import ComplexFiberBundle.Geometry.HodgeVariation.WeakGaugeSystem
import Batteries.Tactic.OpenPrivate
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicGreen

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


open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open private covBar_of_DbarAt from ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicGreen
open private GaugeSystem.smooth_bar_classical from ComplexFiberBundle.Geometry.HodgeVariation.WeakGaugeSystem

namespace GaugeSource

variable (η : MixedForm J)

/-- The gauge normal equation with a smooth mixed source. -/
def Solves (u : Sec J) : Prop :=
  ∀ i z, z ∈ (j.e i).target →
    DbarAt (fun w => P.dag i w ((gaugeD P u).1.val i w)) z (term P η i (u.val i) z)

private theorem glue_solution (s : ℕ → Sec J)
    (h : ∀ i, ∃ S A, ChartL2Limit (j.e i).target (fun n => (s n).val i) S ∧
        ChartL2Limit (j.e i).target (fun n => (gaugeD P (s n)).1.val i) A ∧
        IsWeak P η i S A) :
    ∃ u : Sec J, Solves P η u := by
  have hall (k : ι) : ∃ U V : ℂ → L, WeakSmoothOn (j.e k).target U ∧
      WeakSmoothOn (j.e k).target V ∧ ChartL2Limit (j.e k).target (fun n => (s n).val k) U ∧
      ChartL2Limit (j.e k).target (fun n => (gaugeD P (s n)).1.val k) V ∧
      IsWeak P η k U V := by
    obtain ⟨U,V,hs,ha,he⟩ := h k
    exact smooth_limit P η k U V hs ha he
  choose S A hS hA hs ha he using hall
  obtain ⟨u,hu⟩ := chartLimit_glue continuous_const s S hs hS
  obtain ⟨a,hb⟩ := chartLimit_glue continuous_star (fun n => (gaugeD P (s n)).1) A ha hA
  have hweak (i : ι) : IsWeak P η i (u.val i) (a.val i) := by
    have h₁ : S i =ᵐ[volume.restrict (j.e i).target] u.val i :=
      (ae_restrict_mem (j.e i).open_target.measurableSet).mono fun z hz => (hu i z hz).symm
    have h₂ : A i =ᵐ[volume.restrict (j.e i).target] a.val i :=
      (ae_restrict_mem (j.e i).open_target.measurableSet).mono fun z hz => (hb i z hz).symm
    exact (he i).congr h₁ h₂
  have heq : (gaugeD P u).1 = a := by
    apply Subtype.ext
    funext i z
    by_cases hz : z ∈ (j.e i).target
    · have hd := GaugeSystem.smooth_bar_classical (j.e i).open_target
        (WeakSmoothOn.form i u) (WeakSmoothOn.form i a) (hweak i).1 z hz
      exact dbarUnique P (gaugeD_bar P u i z hz) hd
    · exact ((gaugeD P u).1.property.1 i z hz).trans (a.property.1 i z hz).symm
  refine ⟨u,?_⟩
  unfold Solves
  rw [heq]
  exact fun i => (hweak i).classical (WeakSmoothOn.form i u) (WeakSmoothOn.form i a)



variable [CompactSpace X] [T2Space X]

theorem exists_solution (h : ∀ s : Sec J, gaugeD P s = 0 → s = 0) :
    ∃ u : Sec J, Solves P η u := by
  obtain ⟨t,hl,hv⟩ := source_minimizing P η (source_bound P h η)
  apply glue_solution P η t
  intro i
  obtain ⟨S,A,hs,ha⟩ := hl i
  exact ⟨S,A,hs,ha,isWeak_of_variations P η i S A t hs ha hv⟩

private theorem integral_divergence (alpha : ScalarOneForm j) :
    chartIntegral j alpha.divergence = 0 := by
  let A := Classical.choice (windows_exist j)
  have he (a : X) (i : ι) : A.piece alpha.divergence a i = A.term alpha a i := by
    funext z
    by_cases hz : z ∈ (j.e i).target
    · rw [A.piece_on _ _ _ hz,A.term_on _ _ _ _ hz]
    rw [A.piece_off _ _ _ hz,A.term_off _ _ _ _ hz]
  change A.densityIntegral alpha.divergence = 0
  unfold Windows.densityIntegral
  simp_rw [he]
  exact A.total_zero alpha

theorem energy_identity (u : Sec J) (hu : Solves P η u) :
    gaugePair P (gaugeD P u) (gaugeD P u) + sourceTerm P η u = 0 := by
  let R := reductionAtlas P
  let k := reductionPairing P
  let a := (gaugeD P u).1
  let p : Hol J := ⟨_,dag_mem P a (r' := id) fun z => star_star z⟩
  let alpha := energyForm P u p
  unfold gaugePair sourceTerm
  rw [← chartIntegral_add (gauge_isDensity P _ _) (source_isDensity P η u)]
  refine Eq.trans (chartIntegral_congr j ?_) (integral_divergence alpha)
  intro i z hz
  have hs := gaugeD_bar P u i z hz
  have hd : DbarAt (p.val i) z
      (-⁅higgsPart P i z,P.dag i z ⁅higgsPart P i z,u.val i z⁆⁆ + η.val i z) := by
    have h := hu i z hz
    rw [term,dag_bracket P i z hz,adjointPart,dag_square] at h
    rw [lie_skew]
    exact h
  have sreg : ContDiffAt ℝ ∞ (fun w => R.frame (u.val i w)) z :=
    (asSec P u).property.2.1 i z hz
  have preg := (coordinateForm R id p).2.1 i z hz
  change _ = (dbar (fun w => k.form (u.val i w) (p.val i w)) z).re
  rw [(pairing_rule k (u.val i) (p.val i) z sreg preg).2,
    covBar_of_DbarAt R (u.val i) z _ sreg hs,covBar_of_DbarAt R (p.val i) z _ preg hd,
    map_add,map_neg,← k.invariant (higgsPart P i z) (u.val i z)
      (P.dag i z ⁅higgsPart P i z,u.val i z⁆),← add_assoc,Complex.add_re]
  simp only [Pi.add_apply,gaugeDensity,gaugeD_bracket]
  rfl

end GaugeSource
end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end