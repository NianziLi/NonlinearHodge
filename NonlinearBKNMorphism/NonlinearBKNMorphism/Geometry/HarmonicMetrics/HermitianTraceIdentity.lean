import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HermitianWeightedSquare
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.MatrixReductionForm

noncomputable section
open Filter Matrix
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Frobenius
namespace ComplexFiberBundle.Geometry.HarmonicMetrics

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {H R K P : E → HMat n} {x : E}

local instance cmpMatrixTopology : TopologicalSpace (HMat n) :=
  (inferInstance : NormedAddCommGroup (HMat n)).toUniformSpace.toTopologicalSpace
local instance cmpMatrixModule : Module ℝ (HMat n) :=
  (inferInstance : NormedSpace ℝ (HMat n)).toModule

private def realTr (n : ℕ) : HMat n →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap

/-- The scalar comparison of two Hermitian metrics in a common flat frame. -/
def relativeTrace (R K : E → HMat n) (x : E) : ℝ := (R x * K x).trace.re

theorem relativeTrace_smooth (hr : ContDiffAt ℝ ∞ R x) (hk : ContDiffAt ℝ ∞ K x) :
    ContDiffAt ℝ ∞ (relativeTrace R K) x :=
  (realTr n).contDiff.contDiffAt.comp x (hr.mul hk)

private lemma d_mul {A B : E → HMat n} (ha : DifferentiableAt ℝ A x)
    (hb : DifferentiableAt ℝ B x) (v : E) :
    fderiv ℝ (fun y => A y * B y) x v =
      A x * fderiv ℝ B x v + fderiv ℝ A x v * B x := by
  rw [fderiv_fun_mul' ha hb]
  rfl

private lemma d_const_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E → E →L[ℝ] F} (ha : DifferentiableAt ℝ A x) (v w : E) :
    fderiv ℝ (fun y => A y v) x w = fderiv ℝ A x w v := by
  have h := ha.hasFDerivAt.clm_apply (hasFDerivAt_const v x (𝕜:=ℝ))
  rw [h.fderiv]
  simp

private lemma d_rel (hh : DifferentiableAt ℝ H x)
    (hr : DifferentiableAt ℝ R x) (hk : DifferentiableAt ℝ K x)
    (h₁ : ∀ᶠ y in 𝓝 x, H y * R y = 1) (h₂ : K x * P x = 1) (v : E) :
    fderiv ℝ (fun y => R y * K y) x v =
      (R x * K x) * reductionForm K P x v - reductionForm H R x v * (R x * K x) := by
  have e : (fun y => R y * H y) =ᶠ[𝓝 x] fun _ => 1 :=
    h₁.mono fun _ h => mul_eq_one_comm.mp h
  have hp : R x * fderiv ℝ H x v + fderiv ℝ R x v * H x = 0 := by
    rw [← d_mul hr hh,e.fderiv_eq (𝕜:=ℝ), (hasFDerivAt_const _ x (𝕜:=ℝ)).fderiv]
    rfl
  have hd := congrArg (fun A : HMat n => A * R x) (eq_neg_of_add_eq_zero_right hp)
  simp only [mul_assoc,h₁.self_of_nhds,mul_one,neg_mul] at hd
  have d : fderiv ℝ R x v = -(R x * fderiv ℝ H x v * R x) := by
    rw [mul_assoc,hd]
  rw [d_mul hr hk,d,neg_mul,← sub_eq_add_neg,reductionForm_apply,reductionForm_apply]
  simp only [← mul_assoc]
  rw [mul_assoc (R x) (K x) (P x),h₂,mul_one]

private lemma d_rel_weighted (hh : DifferentiableAt ℝ H x)
    (hr : DifferentiableAt ℝ R x) (hk : DifferentiableAt ℝ K x)
    (h₁ : ∀ᶠ y in 𝓝 x, H y * R y = 1) (h₂ : K x * P x = 1)
    (p₁ : ∀ᶠ y in 𝓝 x, (H y).PosDef) (p₂ : ∀ᶠ y in 𝓝 x, (K y).PosDef) (v : E) :
    fderiv ℝ (fun y => R y * K y) x v =
      R x * (reductionForm K P x v - reductionForm H R x v)ᴴ * K x := by
  let B := reductionForm H R x v
  let C := reductionForm K P x v
  have hB : Bᴴ * H x = H x * B := B_selfAdjoint p₁ h₁.self_of_nhds hh v
  have hC : Cᴴ * K x = K x * C := B_selfAdjoint p₂ h₂ hk v
  have hx : R x * Bᴴ = B * R x := by
    have h := congrArg (fun M : HMat n => R x * M * R x) hB
    change R x * (Bᴴ * H x) * R x = R x * (H x * B) * R x at h
    rw [mul_assoc,mul_assoc Bᴴ,h₁.self_of_nhds,mul_one,← mul_assoc (R x) (H x),
      mul_eq_one_comm.mp h₁.self_of_nhds,one_mul] at h
    exact h
  rw [d_rel hh hr hk h₁ h₂]
  change R x * K x * C - B * (R x * K x) = R x * (C - B)ᴴ * K x
  rw [conjTranspose_sub,mul_sub,sub_mul,hx,mul_assoc (R x) Cᴴ,hC]
  simp only [mul_assoc]

private lemma d_trace (hh : DifferentiableAt ℝ H x)
    (hr : DifferentiableAt ℝ R x) (hk : DifferentiableAt ℝ K x)
    (h₁ : ∀ᶠ y in 𝓝 x, H y * R y = 1) (h₂ : K x * P x = 1) (v : E) :
    fderiv ℝ (relativeTrace R K) x v =
      realTr n (R x * K x * (reductionForm K P x v - reductionForm H R x v)) := by
  have hx : DifferentiableAt ℝ (fun y => R y * K y) x := hr.mul hk
  have h := (realTr n).hasFDerivAt.comp x hx.hasFDerivAt
  change fderiv ℝ ((realTr n) ∘ (fun y => R y * K y)) x v = _
  rw [h.fderiv,ContinuousLinearMap.comp_apply]
  change realTr n (fderiv ℝ (fun y => R y * K y) x v) = _
  rw [d_rel hh hr hk h₁ h₂,mul_sub,map_sub,map_sub]
  congr 1
  exact congrArg Complex.re (trace_mul_comm (reductionForm H R x v) (R x * K x))

private lemma nearby_diff {A : E → HMat n} (ha : ContDiffAt ℝ ∞ A x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ A y :=
  ((ha.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
    fun _ h => h.differentiableAt_one

private lemma trace_second (hh : ContDiffAt ℝ ∞ H x)
    (hr : ContDiffAt ℝ ∞ R x) (hk : ContDiffAt ℝ ∞ K x) (hp : ContDiffAt ℝ ∞ P x)
    (h₁ : ∀ᶠ y in 𝓝 x, H y * R y = 1) (h₂ : ∀ᶠ y in 𝓝 x, K y * P y = 1)
    (p₁ : ∀ᶠ y in 𝓝 x, (H y).PosDef) (p₂ : ∀ᶠ y in 𝓝 x, (K y).PosDef)
    (v w : E) :
    fderiv ℝ (fderiv ℝ (relativeTrace R K)) x v v - fderiv ℝ (relativeTrace R K) x w =
      let D := reductionForm K P x v - reductionForm H R x v
      (R x * Dᴴ * K x * D).trace.re +
        realTr n (R x * K x * ((fderiv ℝ (reductionForm K P) x v v - reductionForm K P x w)
          - (fderiv ℝ (reductionForm H R) x v v - reductionForm H R x w))) := by
  let A := fun y => R y * K y
  let b := fun y => reductionForm K P y v - reductionForm H R y v
  have he : (fun y => fderiv ℝ (relativeTrace R K) y v) =ᶠ[𝓝 x]
      (realTr n) ∘ (fun y => A y * b y) := by
    filter_upwards [nearby_diff hh,nearby_diff hr,nearby_diff hk,
      eventually_eventually_nhds.mpr h₁,h₂] with y hh' hr' hk' h₁' h₂'
    exact d_trace hh' hr' hk' h₁' h₂' v
  have dh := hh.differentiableAt (by simp)
  have dr := hr.differentiableAt (by simp)
  have dk := hk.differentiableAt (by simp)
  have dA : DifferentiableAt ℝ A x := dr.mul dk
  have dB := reductionForm_differentiableAt hh hr
  have dC := reductionForm_differentiableAt hk hp
  have dBv := dB.clm_apply (differentiableAt_const v)
  have dCv := dC.clm_apply (differentiableAt_const v)
  have db : DifferentiableAt ℝ b x := dCv.sub dBv
  have e : fderiv ℝ b x v =
      fderiv ℝ (reductionForm K P) x v v - fderiv ℝ (reductionForm H R) x v v := by
    unfold b
    rw [fderiv_fun_sub dCv dBv,sub_apply,
      d_const_apply dC,d_const_apply dB]
  have hf : ContDiffAt ℝ ∞ (fderiv ℝ (relativeTrace R K)) x :=
    (relativeTrace_smooth hr hk).fderiv_right (by simp)
  have hm : DifferentiableAt ℝ (fun y => A y * b y) x := dA.mul db
  have m := (realTr n).hasFDerivAt.comp x hm.hasFDerivAt
  rw [← d_const_apply (hf.differentiableAt (by simp)) v v,he.fderiv_eq (𝕜:=ℝ),m.fderiv,
    ContinuousLinearMap.comp_apply,d_trace dh dr dk h₁ h₂.self_of_nhds w]
  change realTr n (fderiv ℝ (fun y => A y * b y) x v) - _ = _
  rw [d_mul dA db,e]
  unfold A b
  rw [d_rel_weighted dh dr dk h₁ h₂.self_of_nhds p₁ p₂ v]
  dsimp only
  rw [map_add,add_comm,add_sub_assoc,← map_sub,← mul_sub,sub_sub_sub_comm]
  rfl

variable {ι : Type*} [Fintype ι] {e : ι → E} {Γ : E →L[ℝ] E →L[ℝ] E}

/-- Two harmonic metric equations at x, in the same flat frame and
with the same source orthonormal frame and Christoffel symbol. -/
structure FlatComparisonAt (H R K P : E → HMat n) (x : E)
    (Γ : E →L[ℝ] E →L[ℝ] E) (e : ι → E) : Prop where
  smoothH : ContDiffAt ℝ ∞ H x
  smoothR : ContDiffAt ℝ ∞ R x
  smoothK : ContDiffAt ℝ ∞ K x
  smoothP : ContDiffAt ℝ ∞ P x
  posH : ∀ᶠ y in 𝓝 x, (H y).PosDef
  posK : ∀ᶠ y in 𝓝 x, (K y).PosDef
  invH : ∀ᶠ y in 𝓝 x, H y * R y = 1
  invK : ∀ᶠ y in 𝓝 x, K y * P y = 1
  harmH : (∑ i, (fderiv ℝ (reductionForm H R) x (e i) (e i)
    - reductionForm H R x (Γ (e i) (e i)))) = 0
  harmK : (∑ i, (fderiv ℝ (reductionForm K P) x (e i) (e i)
    - reductionForm K P x (Γ (e i) (e i)))) = 0

/-- The Laplacian of the relative trace is the norm square of the
difference of the logarithmic derivatives. -/
theorem relativeTrace_laplacian (h : FlatComparisonAt H R K P x Γ e) :
    (∑ i, (fderiv ℝ (fderiv ℝ (relativeTrace R K)) x (e i) (e i) -
      fderiv ℝ (relativeTrace R K) x (Γ (e i) (e i)))) =
    ∑ i, let D := reductionForm K P x (e i) - reductionForm H R x (e i)
         (R x * Dᴴ * K x * D).trace.re := by
  simp_rw [trace_second h.smoothH h.smoothR h.smoothK h.smoothP
    h.invH h.invK h.posH h.posK]
  rw [Finset.sum_add_distrib,← map_sum,← Finset.mul_sum,Finset.sum_sub_distrib,
    h.harmK,h.harmH,sub_zero,mul_zero,map_zero,add_zero]

/-- The relative trace descends because a common change of flat frame
acts on the relative matrix by conjugation. -/
theorem relativeTrace_descends {D S Γ : Type*} [SMul Γ D] {π : D → S}
    (hs : Function.Surjective π)
    (ht : ∀ a b : D, π b = π a → ∃! γ : Γ, γ • a = b)
    {R K : D → HMat n}
    (he : ∀ γ : Γ, ∃ A A' : HMat n, A * A' = 1 ∧ A' * A = 1 ∧
      ∀ d, R (γ • d) = A * R d * Aᴴ ∧ K (γ • d) = (A')ᴴ * K d * A') :
    ∃ F : S → ℝ, ∀ d, F (π d) = (R d * K d).trace.re := by
  choose σ hσ using hs
  refine ⟨fun s => (R (σ s) * K (σ s)).trace.re,?_⟩
  intro d
  obtain ⟨γ,hγ,_⟩ := ht d (σ (π d)) (hσ _)
  obtain ⟨A,A',-,hA,h⟩ := he γ
  dsimp only
  rw [← hγ,(h d).1,(h d).2]
  have hh : Aᴴ * A'ᴴ = 1 := by rw [← conjTranspose_mul,hA,conjTranspose_one]
  apply congrArg Complex.re
  calc
    _ = (A * R d * (Aᴴ * A'ᴴ) * K d * A').trace := by simp only [mul_assoc]
    _ = (A' * (A * R d * K d)).trace := by rw [hh,mul_one,trace_mul_comm]
    _ = _ := by rw [← mul_assoc,← mul_assoc,hA,one_mul]

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
