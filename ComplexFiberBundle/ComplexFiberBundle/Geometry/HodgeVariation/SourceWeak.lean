import ComplexFiberBundle.Geometry.HodgeVariation.SourceTests
import ComplexFiberBundle.Geometry.HodgeVariation.WeakGaugeSystem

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


private theorem CompactTestLimit.plus_smooth {K : Set ℂ} (hK : IsCompact K)
    {u : ℕ → ℂ → ℂ} {U V : ℂ → ℂ}
    (h : CompactTestLimit K u U) (hv : ContinuousOn V K) :
    CompactTestLimit K (fun n z => u n z + V z) (fun z => U z + V z) := by
  intro χ hχ
  obtain ⟨h₁,h₂,h₃⟩ := h χ hχ
  have hi : IntegrableOn (fun z => V z * χ z) K volume :=
    ContinuousOn.integrableOn_compact hK (hv.mul hχ)
  simp only [add_mul]
  refine ⟨fun n => (h₁ n).add hi,h₂.add hi,?_⟩
  simp only [integral_add (h₁ _) hi,integral_add h₂ hi]
  exact h₃.add tendsto_const_nhds

namespace GaugeSource

variable (η : MixedForm J) (i : ι) (S A : ℂ → L)

def term (z : ℂ) : L :=
  P.dag i z ⁅adjointPart P i z,⁅higgsPart P i z,S z⁆⁆ + η.val i z

def IsWeak : Prop :=
  (∀ l : L →ₗ[ℂ] ℂ, WeakBar (j.e i).target (l ∘ S) (l ∘ A)) ∧
  ∀ l : L →ₗ[ℂ] ℂ, WeakBar (j.e i).target (fun z => l (P.dag i z (A z)))
    (l ∘ term P η i S)

theorem isWeak_of_variations [T2Space X] [CompactSpace X] (s : ℕ → Sec J)
    (hs : ChartL2Limit (j.e i).target (fun n => (s n).val i) S)
    (ha : ChartL2Limit (j.e i).target (fun n => (gaugeD P (s n)).1.val i) A)
    (h : ∀ t : Sec J, Tendsto (fun n => gaugePair P (gaugeD P t) (gaugeD P (s n)) +
      sourceTerm P η t) atTop (𝓝 0)) : IsWeak P η i S A := by
  refine ⟨gauge_weak_first P i Subset.rfl s S A hs ha,?_⟩
  intro l
  obtain ⟨w,rfl⟩ := P.reduction.pair.surjective l
  intro φ hp hk hsub
  have hA := ha.antilinear hk hsub
    (fun n l z hz => ((gaugeD P (s n)).1.property.2.1 i z (hsub hz) l).continuousAt.continuousWithinAt)
    (testAdj P i w) (fun x z hz =>
      (testAdj_cont P i w (hsub hz) (LocalFieldAt.const x z)).continuousWithinAt)
  have hS := hs.antilinear hk hsub
    (fun n l z hz => ((s n).property.2.1 i z (hsub hz) l).continuousAt.continuousWithinAt)
    (testDouble P i w) (fun x z hz => (testDouble_cont P i w x (hsub hz)).continuousWithinAt)
  have hE : ContinuousOn (fun z => P.reduction.pair w (η.val i z)) (tsupport φ) :=
    fun z hz => (η.property.2.1 i z (hsub hz) (P.reduction.pair w)).continuousAt.continuousWithinAt
  simp only [Function.comp_apply,term,map_add]
  apply weak_test_limit hp hk hA (hS.plus_smooth hk hE)
  refine (source_test_complex P η s h i w φ hp hk hsub).congr' (Eventually.of_forall fun n => ?_)
  apply integral_congr_ae
  filter_upwards with z
  rw [sourceTest,gaugeTestValue,gaugeD_bracket,add_mul,add_assoc]
  rfl

variable {P η i S A}

theorem IsWeak.congr {S' A' : ℂ → L} (h : IsWeak P η i S A)
    (hs : S =ᵐ[volume.restrict (j.e i).target] S')
    (ha : A =ᵐ[volume.restrict (j.e i).target] A') : IsWeak P η i S' A' := by
  constructor
  · intro l
    exact (h.1 l).congr (hs.mono fun _ hz => congrArg l hz) (ha.mono fun _ hz => congrArg l hz)
  · intro l
    apply (h.2 l).congr
    · filter_upwards [ha] with z hz
      rw [hz]
    · filter_upwards [hs] with z hz
      simp only [Function.comp_apply,term,hz]

theorem IsWeak.classical (h : IsWeak P η i S A)
    (hs : WeakSmoothOn (j.e i).target S) (ha : WeakSmoothOn (j.e i).target A)
    (z : ℂ) (hz : z ∈ (j.e i).target) :
    DbarAt (fun w => P.dag i w (A w)) z (term P η i S z) := by
  intro l
  have hf := ha.dag P
  have hg := ((WeakSmoothOn.qstar P i).bracket ((WeakSmoothOn.q P i).bracket hs)).dag P
  have hu : ContDiffOn ℝ ∞ (fun w => l (P.dag i w (A w))) (j.e i).target :=
    fun w hw => (hf w hw l).contDiffWithinAt
  have hv : ContDiffOn ℝ ∞ (l ∘ term P η i S) (j.e i).target := by
    intro w hw
    simp only [Function.comp_def,term,map_add]
    exact ((hg w hw l).add (η.property.2.1 i w hw l)).contDiffWithinAt
  have hd := (hf z hz l).differentiableAt (by simp)
  have de := (h.2 l).dbar_eq (j.e i).open_target hu hv hz
  refine ⟨_,hd.hasFDerivAt,?_⟩
  change _ = I * (_ - 2 * l (term P η i S z))
  rw [Function.comp_apply] at de
  rw [← de]
  simp only [dbar,smul_eq_mul]
  ring_nf
  simp [I_sq]

end GaugeSource
end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end