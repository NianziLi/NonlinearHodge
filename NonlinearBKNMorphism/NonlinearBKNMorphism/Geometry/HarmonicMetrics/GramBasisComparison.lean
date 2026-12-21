import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HarmonicMetricComparison
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuGlobalThreeForm
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GramDifferential

noncomputable section

open Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius ComplexOrder
namespace ComplexFiberBundle.Geometry.HarmonicMetrics
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance gcTopology : TopologicalSpace (HMat n) := gramTopology
local instance gcModule : Module ℝ (HMat n) := gramModule

/-- Put one of two independently unitary bases into the other. -/
def frameGram {D : Type*} (P : HMat n) (H : D → HMat n) (x : D) : HMat n :=
  Pᴴ * H x * P

def frameGramInv {D : Type*} (Q : HMat n) (R : D → HMat n) (x : D) : HMat n :=
  Q * R x * Qᴴ

private theorem cancel_middle {P Q : HMat n} (h : P * Q = 1) (U V : HMat n) :
    U * P * (Q * V) = U * V := by rw [← mul_assoc, mul_assoc U, h, mul_one]

theorem frameGram_data {H R : E → HMat n} {x : E} {P Q : HMat n}
    (h : P * Q = 1) (h' : Q * P = 1) (hH : ContDiffAt ℝ ∞ H x)
    (hR : ContDiffAt ℝ ∞ R x) (hpos : (H x).PosDef) (hr : H x * R x = 1) :
    ContDiffAt ℝ ∞ (frameGram P H) x ∧ ContDiffAt ℝ ∞ (frameGramInv Q R) x ∧
    (frameGram P H x).PosDef ∧ frameGram P H x * frameGramInv Q R x = 1 := by
  refine ⟨(contDiffAt_const.mul hH).mul contDiffAt_const,
    (contDiffAt_const.mul hR).mul contDiffAt_const, ?_, ?_⟩
  · have hu : IsUnit P := (⟨P,Q,h,h'⟩ : (HMat n)ˣ).isUnit
    exact hpos.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hu)
  · unfold frameGram frameGramInv
    rw [← mul_assoc _ _ (Qᴴ), cancel_middle h, mul_assoc _ (H x) (R x), hr, mul_one,
      ← conjTranspose_mul, h', conjTranspose_one]

theorem frameGram_derivative {H R : E → HMat n} {x : E} {P Q : HMat n}
    (h : P * Q = 1) (hH : DifferentiableAt ℝ H x) (v : E) :
    reductionForm (frameGram P H) (frameGramInv Q R) x v = Q * reductionForm H R x v * P := by
  have hc : DifferentiableAt ℝ (fun _ : E => Pᴴ) x := differentiableAt_const _
  have hl : DifferentiableAt ℝ (fun z => Pᴴ * H z) x := hc.mul hH
  rw [reductionForm_apply,reductionForm_apply]
  unfold frameGram frameGramInv
  rw [fdMul hl (differentiableAt_const _), fdMul hc hH, fderiv_const_apply,
    fderiv_const_apply, zero_apply, zero_mul, mul_zero, zero_add, add_zero,
    ← mul_assoc _ _ P, cancel_middle (show Qᴴ * Pᴴ = 1 by rw [← conjTranspose_mul,h,conjTranspose_one]),
    ← mul_assoc]

private def basisConjugate (Q P : HMat n) : HMat n →L[ℝ] HMat n :=
  ((ContinuousLinearMap.mul ℝ (HMat n)).flip P).comp
    (ContinuousLinearMap.mul ℝ (HMat n) Q)

theorem frameGram_trace {H R : E → HMat n} {x : E} {P Q : HMat n}
    (h : P * Q = 1) (hH : ContDiffAt ℝ ∞ H x) (hR : ContDiffAt ℝ ∞ R x)
    {ι : Type*} [Fintype ι] (e : ι → E) (Γ : E → E → E)
    (ht : ∑ i, (fderiv ℝ (reductionForm H R) x (e i) (e i) -
        reductionForm H R x (Γ (e i) (e i))) = 0) :
    ∑ i, (fderiv ℝ (reductionForm (frameGram P H) (frameGramInv Q R)) x (e i) (e i) -
      reductionForm (frameGram P H) (frameGramInv Q R) x (Γ (e i) (e i))) = 0 := by
  let L := basisConjugate Q P
  let B := reductionForm H R
  let B' := reductionForm (frameGram P H) (frameGramInv Q R)
  let L' : (E →L[ℝ] HMat n) →L[ℝ] E →L[ℝ] HMat n := ContinuousLinearMap.compL ℝ E (HMat n) (HMat n) L
  have he : B' =ᶠ[𝓝 x] L' ∘ B := by
    filter_upwards [(hH.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y hy
    exact ContinuousLinearMap.ext fun v => frameGram_derivative h (hy.differentiableAt (by simp)) v
  have hD := congrArg L ht
  rw [map_sum,map_zero] at hD
  apply Eq.trans _ hD
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_sub]
  have db : DifferentiableAt ℝ B x := reductionForm_differentiableAt hH hR
  change fderiv ℝ B' x (e i) (e i) - B' x (Γ (e i) (e i)) = _
  rw [he.fderiv_eq,he.self_of_nhds,fderiv_comp x L'.differentiableAt db,L'.fderiv]
  rfl

section covering

open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open Siu
open scoped Manifold

variable [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  {D : Type*} [TopologicalSpace D] {π : D → X} {g : X → Bil E}

def sheetwiseEquation (π : D → X) (g : X → Bil E) (H R : D → HMat n) : Prop :=
  ∀ (p : X) (z : E), z ∈ (chartAt E p).target →
    ∀ τ : E → D, LiftGerm π p z τ →
      let m := metricInChart g p
      let B := reductionForm (H ∘ τ) (R ∘ τ)
      ContDiffAt ℝ ∞ (H ∘ τ) z ∧ ContDiffAt ℝ ∞ (R ∘ τ) z ∧
      ∀ e : Fin (Module.finrank ℝ E) → E, SpatialFrame m z e →
        (∑ i, (fderiv ℝ B z (e i) (e i) - B z (metricChristoffel m z (e i) (e i)))) = 0

/-- Relative trace comparison on a fixed cover, where the two original
unitary bases may differ by a constant invertible matrix. -/
theorem covered_comparison {Γ : Type*} [SMul Γ D]
    (hg : IsSmoothRiemannianMetric E g)
    (hc : IsCoveringMap π) (hs : Function.Surjective π)
    (ht : ∀ a b : D, π b = π a → ∃! γ : Γ, γ • a = b)
    {H R K T : D → HMat n} {P Q : HMat n} (h : P * Q = 1) (h' : Q * P = 1)
    (hH : ∀ d, (H d).PosDef ∧ H d * R d = 1)
    (hK : ∀ d, (K d).PosDef ∧ K d * T d = 1)
    (hframe : ∀ γ : Γ, ∃ A A' : HMat n, A * A' = 1 ∧ A' * A = 1 ∧
      ∀ d, R (γ • d) = A * R d * Aᴴ ∧ K (γ • d) = (P * A' * Q)ᴴ * K d * (P * A' * Q))
    (h₁ : sheetwiseEquation π g H R)
    (h₂ : sheetwiseEquation π g K T)
    {p : X} {z : E} (hz : z ∈ (chartAt E p).target)
    {τ : E → D} (hτ : LiftGerm π p z τ) (v : E) :
    reductionForm (H ∘ τ) (R ∘ τ) z v =
      Q * reductionForm (K ∘ τ) (T ∘ τ) z v * P := by
  let L := frameGram P K
  let U := frameGramInv Q T
  have hL (γ : Γ) : ∃ A A' : HMat n, A * A' = 1 ∧ A' * A = 1 ∧
      ∀ d, R (γ • d) = A * R d * Aᴴ ∧ L (γ • d) = A'ᴴ * L d * A' := by
    obtain ⟨A,A',ha,hb,he⟩ := hframe γ
    refine ⟨A,A',ha,hb,fun d => ⟨(he d).1,?_⟩⟩
    have hP : P * A' * Q * P = P * A' := by rw [mul_assoc _ Q P,h',mul_one]
    unfold L frameGram
    rw [(he d).2, ← mul_assoc Pᴴ, ← mul_assoc Pᴴ, ← conjTranspose_mul, hP, mul_assoc _ (P * A' * Q) P,
      hP,conjTranspose_mul]
    simp only [mul_assoc]
  obtain ⟨F,hF⟩ := relativeTrace_descends hs ht hL
  have trace (a : X) (x : E) (l : E → D) (hl : LiftGerm π a x l) :
      F ∘ (chartAt E a).symm =ᶠ[𝓝 x] relativeTrace (R ∘ l) (L ∘ l) := by
    filter_upwards [hl] with y hy
    rw [Function.comp_apply, ← hy.2, hF]
    rfl
  have data (d : D) : (L d).PosDef ∧ L d * U d = 1 := by
    have hkd : ContDiffAt ℝ ∞ (fun _ : E => K d) 0 := contDiffAt_const
    have htd : ContDiffAt ℝ ∞ (fun _ : E => T d) 0 := contDiffAt_const
    exact (frameGram_data h h' hkd htd (hK d).1 (hK d).2).2.2
  have flat (a : X) (x : E) (hx : x ∈ (chartAt E a).target) (l : E → D) (hl : LiftGerm π a x l)
      (e : Fin (Module.finrank ℝ E) → E) (he : SpatialFrame (metricInChart g a) x e) :
      FlatComparisonAt (H ∘ l) (R ∘ l) (L ∘ l) (U ∘ l) x (metricChristoffel (metricInChart g a) x) e := by
    obtain ⟨dh,dr,hb⟩ := h₁ a x hx l hl
    obtain ⟨dk,dt,hc⟩ := h₂ a x hx l hl
    have dd := frameGram_data h h' dk dt (hK (l x)).1 (hK (l x)).2
    exact ⟨dh,dr,dd.1,dd.2.1,Eventually.of_forall (fun y => (hH (l y)).1),
      Eventually.of_forall (fun y => (data (l y)).1),Eventually.of_forall (fun y => (hH (l y)).2),
      Eventually.of_forall (fun y => (data (l y)).2),hb e he,
      frameGram_trace h dk dt e (fun u w => metricChristoffel (metricInChart g a) x u w) (hc e he)⟩
  have cmp : LocalComparisons g F n := by
    intro a x hx e he
    obtain ⟨l,hl⟩ := existsLiftGerm hc hs a hx
    exact ⟨_,_,_,_,flat a x hx l hl e he,trace a x l hl⟩
  obtain ⟨e,he⟩ := spatialFrame_exists (g := metricInChart g p) (x := z)
    (fun _ _ => hg.1 _ _ _) (chart_positive hg.2.1 p hz)
  rw [comparison_global hg (cmp.smooth hg) cmp p z hz e he (flat p z hz τ hτ e he)
    (trace p z τ hτ)]
  exact frameGram_derivative h ((h₂ p z hz τ hτ).1.differentiableAt (by simp)) v

end covering

end ComplexFiberBundle.Geometry.HarmonicMetrics
