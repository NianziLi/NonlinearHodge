import ComplexFiberBundle.Geometry.HodgeVariation.WeakGaugeSystem
import ComplexFiberBundle.Geometry.HodgeVariation.BarLocalSmooth
import ComplexFiberBundle.Geometry.HodgeVariation.BarGlue
import ComplexFiberBundle.Geometry.HodgeVariation.ChartLimitGlue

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


namespace GaugeSystem

variable (i : ι) (b : Bar J) (p : Hol J) (S A : ℂ → L)

theorem smooth_limit {s a : ℕ → ℂ → L} (hs : ChartL2Limit (j.e i).target s S)
    (ha : ChartL2Limit (j.e i).target a A) (h : IsWeak P i b p S A) :
    ∃ S' A' : ℂ → L, WeakSmoothOn (j.e i).target S' ∧ WeakSmoothOn (j.e i).target A' ∧
      ChartL2Limit (j.e i).target s S' ∧ ChartL2Limit (j.e i).target a A' ∧
      IsWeak P i b p S' A' := by
  have hf (k : GaugeIndex L) : rhs P i p S A k =ᵐ[volume.restrict (j.e i).target]
      fun z => source P i b p k z + ∑ a, ((0:ℂ) * state P i b S A a z +
        coupling P i k a z * conj (state P i b S A a z)) := by
    apply Eventually.of_forall
    intro z
    simp only [zero_mul,zero_add]
    exact rhs_eq P i b p S A k z
  have hr := local_smooth_of_weakBar (j.e i).open_target (state_memLp P i b S A hs ha)
    (state_equation P i b p S A h) (P := fun _ _ _ => 0) hf
    (source_smooth P i b p) (fun _ _ => contDiffOn_const) (coupling_smooth P i)
  obtain ⟨S',A',hS',hA',hs',ha'⟩ := upgrade P i b S A
    (fun k => glue_smooth_representative (hr k))
  exact ⟨S',A',hS',hA',hs.congr hs',ha.congr ha',h.congr hs' ha'⟩

theorem glue_weak (s : ℕ → Sec J)
    (h : ∀ i, ∃ S A, ChartL2Limit (j.e i).target (fun n => (s n).val i) S ∧
        ChartL2Limit (j.e i).target (fun n => (gaugeD P (s n)).1.val i) A ∧
        IsWeak P i b p S A) :
    ∃ (u : Sec J) (a : Bar J), ∀ i z, z ∈ (j.e i).target →
      DbarAt (u.val i) z (a.val i z) ∧
      ChernAt P i (fun w => b.val i w - a.val i w) z
        ⁅adjointPart P i z,p.val i z - ⁅higgsPart P i z,u.val i z⁆⁆ := by
  have hall (k : ι) : ∃ U V : ℂ → L, WeakSmoothOn (j.e k).target U ∧
      WeakSmoothOn (j.e k).target V ∧ ChartL2Limit (j.e k).target (fun n => (s n).val k) U ∧
      ChartL2Limit (j.e k).target (fun n => (gaugeD P (s n)).1.val k) V ∧
      IsWeak P k b p U V := by
    obtain ⟨U,V,hs,ha,he⟩ := h k
    exact smooth_limit P k b p U V hs ha he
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

end GaugeSystem
end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end