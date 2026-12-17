import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Set Filter
open scoped Topology NNReal ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]


/-- Uniform smallness of the solution, gradient and residual on a fixed
ball. The time depends only on the bounds, not on the operators. -/
theorem correction_window (C L M : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      C * t * (2*M+1) ≤ r ∧ C * Real.sqrt t * (2*M+1) ≤ r ∧
      L * (C * t + C * Real.sqrt t) + C * Real.sqrt t ≤ 1/2 := by
  have h₁ : Continuous (fun t : ℝ => C * t * (2*M+1)) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have h₂ : Continuous (fun t : ℝ => C * Real.sqrt t * (2*M+1)) :=
    (continuous_const.mul Real.continuous_sqrt).mul continuous_const
  have h₃ : Continuous (fun t : ℝ => L * (C*t + C*Real.sqrt t) + C*Real.sqrt t) :=
    (continuous_const.mul ((continuous_const.mul continuous_id).add
      (continuous_const.mul Real.continuous_sqrt))).add (continuous_const.mul Real.continuous_sqrt)
  have hu : ∀ᶠ t : ℝ in 𝓝 0, C*t*(2*M+1) < r ∧ C*Real.sqrt t*(2*M+1) < r ∧
      L*(C*t + C*Real.sqrt t) + C*Real.sqrt t < 1/2 :=
    (h₁.continuousAt.eventually (gt_mem_nhds (by simpa using hr))).and
      ((h₂.continuousAt.eventually (gt_mem_nhds (by simpa using hr))).and
      (h₃.continuousAt.eventually (gt_mem_nhds (by norm_num))))
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨δ/2,half_pos hδ,fun t ht ht' => ?_⟩
  have hb : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht]
    linarith
  exact ⟨(h hb).1.le,(h hb).2.1.le,(h hb).2.2.le⟩

/-- Quantitative contraction in the equation for the source. -/
theorem correction_lipschitz (P : X →L[ℝ] Y) (D : X →L[ℝ] Z) (R : X →L[ℝ] X)
    (N : Y → Z → X) {L r B p d e : ℝ} (hL : 0 ≤ L)
    (hP : ‖P‖ ≤ p) (hD : ‖D‖ ≤ d) (hR : ‖R‖ ≤ e)
    (hp : p*B ≤ r) (hd : d*B ≤ r) (he : L*(p+d) + e ≤ 1/2)
    (hN : ∀ y y' z z', ‖y‖ ≤ r → ‖y'‖ ≤ r → ‖z‖ ≤ r → ‖z'‖ ≤ r →
      ‖N y z - N y' z'‖ ≤ L * (‖y-y'‖ + ‖z-z'‖)) :
    ∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B →
      ‖N (P x) (D x) - R x - (N (P y) (D y) - R y)‖ ≤ ‖x-y‖/2 := by
  have h₁ (x : X) : ‖P x‖ ≤ p * ‖x‖ :=
    (P.le_opNorm x).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
  have h₂ (x : X) : ‖D x‖ ≤ d * ‖x‖ :=
    (D.le_opNorm x).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have h₃ (x : X) : ‖R x‖ ≤ e * ‖x‖ :=
    (R.le_opNorm x).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  have h₄ (x : X) (hx : ‖x‖ ≤ B) : ‖P x‖ ≤ r :=
    (h₁ x).trans ((mul_le_mul_of_nonneg_left hx ((norm_nonneg P).trans hP)).trans hp)
  have h₅ (x : X) (hx : ‖x‖ ≤ B) : ‖D x‖ ≤ r :=
    (h₂ x).trans ((mul_le_mul_of_nonneg_left hx ((norm_nonneg D).trans hD)).trans hd)
  intro x y hx hy
  have h := hN _ _ _ _ (h₄ x hx) (h₄ y hy) (h₅ x hx) (h₅ y hy)
  rw [← map_sub,← map_sub] at h
  rw [sub_sub_sub_comm,← map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (h.trans
    (mul_le_mul_of_nonneg_left (add_le_add (h₁ _) (h₂ _)) hL)) (h₃ _)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right he (norm_nonneg (x-y))]

omit [NormedSpace ℝ X] in
theorem correction_fixedPoint [CompleteSpace X] (G : X → X) {M : ℝ}
    (hM : ‖G 0‖ ≤ M)
    (hc : ∀ x y, ‖x‖ ≤ 2*M+1 → ‖y‖ ≤ 2*M+1 → ‖G x - G y‖ ≤ ‖x-y‖/2) :
    ∃ u, ‖u‖ < 2*M+1 ∧ u = G u ∧ ∀ v, ‖v‖ ≤ 2*M+1 → v = G v → v = u := by
  have hm := (norm_nonneg _).trans hM
  let S := {x : X | ‖x‖ ≤ 2*M+1}
  have hz : (0 : X) ∈ S := by
    change ‖(0 : X)‖ ≤ 2*M+1
    rw [norm_zero]
    linarith
  have hb (x : X) (hx : x ∈ S) : ‖G x‖ < 2*M+1 := by
    have h := hc x 0 hx hz
    rw [sub_zero] at h
    have hh := norm_le_norm_sub_add (G x) (G 0)
    change ‖x‖ ≤ 2*M+1 at hx
    linarith
  let H : S → S := fun x => ⟨G x.val,(hb x x.property).le⟩
  have hc' : ContractingWith ⟨1/2,by norm_num⟩ H := by
    refine ⟨by exact_mod_cast (show (1:ℝ)/2 < 1 by norm_num),?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (G x.val) (G y.val) ≤ 1/2 * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]
    linarith only [hc _ _ x.property y.property]
  have hS : IsClosed S := isClosed_le continuous_norm continuous_const
  let : CompleteSpace S := hS.completeSpace_coe
  let : Nonempty S := ⟨⟨0,hz⟩⟩
  let u := hc'.fixedPoint H
  have hu : G u.val = u.val := congrArg Subtype.val hc'.fixedPoint_isFixedPt
  refine ⟨u.val,hu ▸ hb u u.property,hu.symm,?_⟩
  intro v hv hv'
  have h' : Function.IsFixedPt H ⟨v,hv⟩ := Subtype.ext hv'.symm
  exact congrArg Subtype.val (hc'.fixedPoint_unique h')


variable [CompleteSpace X]

/-- Solve the nonlinear source equation on a ball controlled by the initial
source, uniformly over all triples of operators with the prescribed growth. -/
theorem shortTimeCorrection (P : ℝ → X →L[ℝ] Y) (D : ℝ → X →L[ℝ] Z)
    (R : ℝ → X →L[ℝ] X) (N : Y → Z → X) {C L r : ℝ}
    (_hC : 0 ≤ C) (hL : 0 ≤ L) (hr : 0 < r)
    (hP : ∀ T, 0 < T → ‖P T‖ ≤ C*T)
    (hD : ∀ T, 0 < T → ‖D T‖ ≤ C*Real.sqrt T)
    (hR : ∀ T, 0 < T → ‖R T‖ ≤ C*Real.sqrt T)
    (hN : ∀ y y' z z', ‖y‖ ≤ r → ‖y'‖ ≤ r → ‖z‖ ≤ r → ‖z'‖ ≤ r →
      ‖N y z - N y' z'‖ ≤ L * (‖y-y'‖ + ‖z-z'‖)) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T, 0 < T → T ≤ T₀ →
      (∃ f, ‖f‖ < 2*‖N 0 0‖+1 ∧ f = N (P T f) (D T f) - R T f ∧
        ∀ g, ‖g‖ ≤ 2*‖N 0 0‖+1 → g = N (P T g) (D T g) - R T g → g = f) ∧
      ∀ x y, ‖x‖ ≤ 2*‖N 0 0‖+1 → ‖y‖ ≤ 2*‖N 0 0‖+1 →
        ‖N (P T x) (D T x) - R T x - (N (P T y) (D T y) - R T y)‖ ≤ ‖x-y‖/2 := by
  obtain ⟨T₀,h₀,h⟩ := correction_window C L ‖N 0 0‖ hr
  refine ⟨T₀,h₀,?_⟩
  intro T hT hT'
  obtain ⟨hp,hd,he⟩ := h T hT hT'
  have hc := correction_lipschitz (P T) (D T) (R T) N hL (hP T hT) (hD T hT)
    (hR T hT) hp hd he hN
  exact ⟨correction_fixedPoint (fun f => N (P T f) (D T f) - R T f)
    (M := ‖N 0 0‖) (by simp) hc,hc⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
