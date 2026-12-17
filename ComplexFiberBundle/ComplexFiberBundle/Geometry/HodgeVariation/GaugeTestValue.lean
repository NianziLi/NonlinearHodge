import ComplexFiberBundle.Geometry.HodgeVariation.LocalGaugeTest
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeDifferential

noncomputable section
open Set Complex LieAlgebra Filter
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J}

open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault

private theorem scalar_dbar_value {φ : ℂ → ℂ} {z a : ℂ}
    (h : ScalarBar φ z a) : dbar φ z = a := by
  obtain ⟨D,hD,hI⟩ := h
  unfold dbar
  simp only [hD.fderiv,hI,smul_eq_mul]
  rw [← mul_assoc I I,I_mul_I]
  ring

private theorem dbar_off {φ : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport φ) :
    dbar φ z = 0 := by
  unfold dbar
  simp [fderiv_of_notMem_tsupport ℝ hz]

variable (P : HiggsData J)

/-- The complex density defining the formal adjoint, paired with a scalar
test in the i-th chart. -/
def gaugeTestValue (i : ι) (w : L) (φ : ℂ → ℂ) (b : Bar J) (p : Hol J) (z : ℂ) : ℂ :=
  P.reduction.pair w (P.dag i z (b.val i z)) * dbar φ z +
    P.reduction.pair w (P.dag i z ⁅adjointPart P i z,p.val i z⁆) * φ z

theorem gaugeTestValue_off (i : ι) (w : L) (φ : ℂ → ℂ) (b : Bar J) (p : Hol J)
    {z : ℂ} (hz : z ∉ tsupport φ) : gaugeTestValue P i w φ b p z = 0 := by
  simp [gaugeTestValue,dbar_off hz,image_eq_zero_of_notMem_tsupport hz]

theorem gaugeTestValue_I (i : ι) (w : L) (φ : ℂ → ℂ) (b : Bar J) (p : Hol J)
    (hφ : ContDiff ℝ ∞ φ) :
    gaugeTestValue P i w (fun z => I * φ z) b p =
      fun z => I * gaugeTestValue P i w φ b p z := by
  funext z
  rw [gaugeTestValue,gaugeTestValue,dbar_mul (differentiableAt_const I)
    (hφ.differentiable (by simp) z),dbar_hol (differentiableAt_const I)]
  ring

theorem gaugeTestValue_chart (i : ι) (w : L) (φ : ℂ → ℂ) (b : Bar J) (p : Hol J)
    (hφ : ContDiff ℝ ∞ φ) {t : Sec J}
    (ht : ∀ z ∈ (j.e i).target, t.val i z = φ z • w)
    (z : ℂ) (hz : z ∈ (j.e i).target) :
    gaugeTestValue P i w φ b p z =
      P.reduction.pair ((gaugeD P t).1.val i z) (P.dag i z (b.val i z)) +
      P.reduction.pair ((gaugeD P t).2.val i z) (P.dag i z (p.val i z)) := by
  unfold gaugeTestValue
  congr 1
  · let ℓ := P.reduction.pair (P.dag i z (b.val i z))
    have h := scalar_dbar_value (gaugeD_bar P t i z hz ℓ)
    have he : (fun y => ℓ (t.val i y)) =ᶠ[𝓝 z] fun y => φ y * ℓ w := by
      filter_upwards [(j.e i).open_target.eventually_mem hz] with y hy
      rw [ht y hy,map_smul,smul_eq_mul]
    rw [dbar_congr he,dbar_mul (hφ.differentiable (by simp) z) (differentiableAt_const _),
      dbar_hol (differentiableAt_const _),mul_zero,add_zero] at h
    rw [P.reduction.symmetric w,P.reduction.symmetric ((gaugeD P t).1.val i z),mul_comm]
    exact h
  · rw [gaugeD_bracket,ht z hz,lie_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,
      dag_bracket P i z hz,adjointPart,dag_square]
    have h := P.reduction.adInvariant (higgsPart P i z) w (P.dag i z (p.val i z))
    rw [← lie_skew (higgsPart P i z) (P.dag i z (p.val i z)),map_neg] at h
    rw [eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using h :
      P.reduction.pair ⁅higgsPart P i z,w⁆ (P.dag i z (p.val i z)) -
      P.reduction.pair w ⁅P.dag i z (p.val i z),higgsPart P i z⁆ = 0),mul_comm]

theorem gaugeDensity_off {t : Sec J} (b : Bar J) (p : Hol J) (k : ι) (z : ℂ)
    (hz : z ∈ (j.e k).target) (ht : ∀ᶠ y in 𝓝 z, t.val k y = 0) :
    gaugeDensity P (gaugeD P t) (b,p) k z = 0 := by
  have h : (gaugeD P t).1.val k z = 0 := by
    apply dbarUnique P (gaugeD_bar P t k z hz)
    intro ℓ
    obtain ⟨D,hD,hI⟩ := DbarAt.zero (L := L) z ℓ
    refine ⟨D,hD.congr_of_eventuallyEq ?_,hI⟩
    filter_upwards [ht] with y hy
    rw [hy]
  simp [gaugeDensity,h,gaugeD_bracket,ht.self_of_nhds]

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
