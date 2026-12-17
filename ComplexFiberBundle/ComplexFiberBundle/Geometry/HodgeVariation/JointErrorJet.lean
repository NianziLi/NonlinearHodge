import ComplexFiberBundle.Geometry.HodgeVariation.GaugeSobolevInverse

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

namespace ScalarJets
variable {U : Set ℂ} {k : ℕ} {f g : ℕ → ℂ → L}

omit [FiniteDimensional ℂ L] in
theorem varying_scalar (hU : IsOpen U) {a : ℕ → ℂ → ℂ} {b : ℂ → L}
    (ha : JetBound U k a) (hb : WeakSmoothOn U b) :
    ScalarJets U k (fun n z => a n z • b z) := by
  intro l
  apply (ha.mul hU (a := fun z => l (b z)) (fun z hz => hb z hz l)).congr hU
  intro n z _
  rw [map_smul,smul_eq_mul,mul_comm]

omit [FiniteDimensional ℂ L] in
theorem take_bar (hf : ScalarJets U (k+1) f) (hU : IsOpen U)
    (he : ∀ n z, z ∈ U → DbarAt (f n) z (g n z)) :
    ScalarJets U k g := by
  intro l
  have hd : JetBound U k (fun n => dbar (fun z => l (f n z))) :=
    (((hf l).first 1).add (((hf l).first I).mul hU (a := fun _ => I)
        (fun _ _ => contDiffAt_const)) hU).mul hU (a := fun _ => (2:ℂ)⁻¹)
      (fun _ _ => contDiffAt_const)
  apply hd.congr hU
  intro n z hz
  obtain ⟨D,hD,hI⟩ := he n z hz l
  unfold dbar
  simp only [hD.fderiv,hI,smul_eq_mul]
  rw [← mul_assoc I I,I_mul_I]
  ring

variable {i : ι}
theorem take_chern (hf : ScalarJets (j.e i).target (k+1) f)
    (he : ∀ n z, z ∈ (j.e i).target → ChernAt P i (f n) z (g n z)) :
    ScalarJets (j.e i).target k g := by
  have hU := (j.e i).open_target
  have hd : ScalarJets (j.e i).target k (fun n z => P.dag i z (g n z)) :=
    (hf.dag P).take_bar hU he
  apply (hd.dag P).congr hU
  intro n z _
  rw [dag_square]

end ScalarJets

/-- The full linearized equation, including variation of the underlying
complex structure, loses at most one real derivative. -/
theorem joint_error_bound {k : ℕ} (m : ℕ → BeltramiRep j) (b : ℕ → Bar J)
    (p : ℕ → Hol J) (η : ℕ → MixedForm J)
    (he : ∀ n i z, z ∈ (j.e i).target → ∃ c,
      ChernAt P i (beltramiHiggs P (m n) i) z c ∧
      DbarAt ((p n).val i) z (⁅higgsPart P i z,(b n).val i z⁆ + c + (η n).val i z))
    (hm : ∀ i, JetBound (j.e i).target (k+1) (fun n => (m n).v i))
    (hb : ∀ i, ScalarJets (j.e i).target (k+1) (fun n => (b n).val i))
    (hp : ∀ i, ScalarJets (j.e i).target (k+1) (fun n => (p n).val i)) :
    ∀ i, ScalarJets (j.e i).target k (fun n => (η n).val i) := by
  intro i
  have hex (n : ℕ) (z : ℂ) : ∃ c, z ∈ (j.e i).target →
      ChernAt P i (beltramiHiggs P (m n) i) z c ∧
      DbarAt ((p n).val i) z (⁅higgsPart P i z,(b n).val i z⁆ + c + (η n).val i z) := by
    by_cases hz : z ∈ (j.e i).target
    · obtain ⟨c,hc⟩ := he n i z hz
      exact ⟨c,fun _ => hc⟩
    exact ⟨0,fun h => False.elim (hz h)⟩
  choose c hc using hex
  have hU := (j.e i).open_target
  have hq := WeakSmoothOn.q P i
  have hm' : ScalarJets (j.e i).target (k+1) (fun n => beltramiHiggs P (m n) i) :=
    ScalarJets.varying_scalar hU (hm i) hq
  have hC : ScalarJets (j.e i).target k c :=
    hm'.take_chern P (fun n z hz => (hc n z hz).1)
  let rhs := fun n z => ⁅higgsPart P i z,(b n).val i z⁆ + c n z + (η n).val i z
  have hd : ScalarJets (j.e i).target k rhs :=
    (hp i).take_bar hU (fun n z hz => (hc n z hz).2)
  have hw := (((hb i).mono (Nat.le_succ k)).bracket hU hq).add hC hU
  apply (hd.add (hw.neg hU) hU).congr hU
  intro n z _
  unfold rhs
  abel

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end