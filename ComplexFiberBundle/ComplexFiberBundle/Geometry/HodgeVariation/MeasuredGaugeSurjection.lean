import ComplexFiberBundle.Geometry.HodgeVariation.GaugeSobolevInverse
import ComplexFiberBundle.Geometry.HodgeVariation.CompleteMeasurement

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


open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet

namespace GaugeSource

variable [CompactSpace X] [T2Space X]
    {N E : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A closed-domain extension for measurements of mixed forms and of
pairs. Only the two comparisons with the smooth spatial derivatives
are needed before passing to the closures. -/
theorem measured_surjection (h : ∀ u : Sec J, gaugeD P u = 0 → u = 0) (k : ℕ)
    (t : MixedForm J →ₗ[ℂ] N) (T : Bar J × Hol J →ₗ[ℂ] E)
    (ht : ∀ η : ℕ → MixedForm J, (∀ n, ‖t (η n)‖ ≤ 1) →
      ∀ i, ScalarJets (j.e i).target k (fun n => (η n).val i))
    (hT : ∀ u : ℕ → Bar J × Hol J,
      (∀ i, ScalarJets (j.e i).target (k+1) (fun n => (u n).1.val i) ∧
        ScalarJets (j.e i).target (k+1) (fun n => (u n).2.val i)) →
      ∃ C : ℝ, ∀ n, ‖T (u n)‖ ≤ C)
    (D : E →L[ℂ] N)
    (hd : ∀ (η : MixedForm J) (u : Bar J × Hol J),
      (∀ i z, z ∈ (j.e i).target →
        DbarAt (u.2.val i) z (⁅higgsPart P i z,u.1.val i z⁆ + η.val i z)) →
      D (T u) = t η) :
    (∃ S : Measured t →L[ℂ] Measured T,
      (∀ η, S (measureIn t η) = measureIn T (rightInverse P h η)) ∧
      ∀ y : Measured t, D (S y).val = y.val) ∧
    closure (Set.range t) ⊆ Set.range D ∧ (DenseRange t → Function.Surjective D) := by
  let R := rightInverse P h
  have hb (η : ℕ → MixedForm J) (hη : ∀ n, ‖t (η n)‖ ≤ 1) :
      ∃ C : ℝ, ∀ n, ‖T (R (η n))‖ ≤ C := by
    apply hT (R ∘ η)
    intro i
    obtain ⟨hu,hp⟩ := solution_jets P h η k (ht η hη) i
    refine ⟨?_,hp⟩
    have hU := (j.e i).open_target
    apply (((hu.bracket hU (WeakSmoothOn.q P i)).dag P).neg hU).congr hU
    intro n z _
    change _ = -P.dag i z ((gaugeD P (solution P h (η n))).2.val i z)
    rw [gaugeD_bracket]
  have hw (η : MixedForm J) : D (T (R η)) = t η :=
    hd η _ (rightInverse_spec P h η)
  exact ⟨measured_lift_right_inverse t T R hb D hw,closure_range_subset t T R hb D hw,
    fun h' => surjective_of_measured t T R h' hb D hw⟩

end GaugeSource
end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end