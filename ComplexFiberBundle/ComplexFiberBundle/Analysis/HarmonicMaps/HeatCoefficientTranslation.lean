import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u v w

def SmoothBoundedFamily {A S F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace S] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : A → S → F) : Prop :=
  ∃ U : A → (S →ᵇ F), ContDiff ℝ ∞ U ∧ ∀ a s, U a s = f a s

variable {E : Type u} {F : Type v} {S : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace S]

namespace Translation

private def boundedMap (f : S → F) (hf : Continuous f) (C : ℝ) (hb : ∀ p, ‖f p‖ ≤ C) :
    S →ᵇ F :=
  BoundedContinuousFunction.mkOfBound ⟨f,hf⟩ (2*C)
    (BoundedContinuousFunction.dist_le_two_norm' hb)

private def evalMap : (S →ᵇ (E →L[ℝ] F)) →L[ℝ] E →L[ℝ] (S →ᵇ F) := by
  let A (f : S →ᵇ (E →L[ℝ] F)) (x : E) : S →ᵇ F :=
    boundedMap (fun s => f s x) (f.continuous.clm_apply continuous_const) (‖f‖ * ‖x‖)
      (fun s => ((f s).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm s) (norm_nonneg _)))
  let L : (S →ᵇ (E →L[ℝ] F)) →ₗ[ℝ] E →ₗ[ℝ] (S →ᵇ F) :=
    { toFun := fun f =>
      { toFun := A f
        map_add' := fun x y => BoundedContinuousFunction.ext fun s => map_add (f s) x y
        map_smul' := fun r x => BoundedContinuousFunction.ext fun s => map_smul (f s) r x }
      map_add' := fun f g => LinearMap.ext fun _ => BoundedContinuousFunction.ext fun _ => rfl
      map_smul' := fun r f => LinearMap.ext fun _ => BoundedContinuousFunction.ext fun _ => rfl }
  refine LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (E := S →ᵇ (E →L[ℝ] F)) (F := E) (G := S →ᵇ F)
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) L 1 ?_
  intro f x
  rw [one_mul]
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg f) (norm_nonneg x))).mpr
  intro s
  exact ((f s).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm s) (norm_nonneg _))

private lemma evalMap_apply (f : S →ᵇ (E →L[ℝ] F)) (x : E) (s : S) :
    evalMap f x s = f s x := rfl

variable [FiniteDimensional ℝ E]

omit [NormedSpace ℝ F] in
private theorem bound {f : E → F} (hf : Continuous f)
    (he : ∃ c : F, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → f x = c) : ∃ M, ∀ x, ‖f x‖ ≤ M := by
  let := FiniteDimensional.proper ℝ E
  obtain ⟨c,T,hT⟩ := he
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) T).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C ‖c‖,fun x => ?_⟩
  rcases le_total T ‖x‖ with hx|hx
  · rw [hT x hx]
    exact le_max_right _ _
  exact (hC x (by simpa [Metric.mem_closedBall] using hx)).trans (le_max_left _ _)

omit [FiniteDimensional ℝ E] in
private theorem derivative_tail {f : E → F}
    (he : ∃ c : F, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → f x = c) :
    ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → fderiv ℝ f x = 0 := by
  obtain ⟨c,T,hT⟩ := he
  refine ⟨T+1,fun x hx => ?_⟩
  have hc : f =ᶠ[𝓝 x] Function.const E c := by
    filter_upwards [continuous_norm.continuousAt (Ioi_mem_nhds (show T < ‖x‖ by linarith))]
      with y hy
    exact hT y (le_of_lt hy)
  rw [hc.fderiv_eq, fderiv_const]
  rfl

private theorem uniform_derivative {f : E → F} (hf : ContDiff ℝ ∞ f)
    (he : ∃ c : F, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → f x = c) :
    UniformContinuous (fderiv ℝ f) := by
  let := FiniteDimensional.proper ℝ E
  obtain ⟨T,hT⟩ := derivative_tail he
  have hs : HasCompactSupport (fderiv ℝ f) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) T)
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hx (hT x h.le)
  exact hs.uniformContinuous_of_continuous (hf.continuous_fderiv (by simp))

private theorem translate_exists {f : E → F} (hf : ContDiff ℝ ∞ f)
    (he : ∃ c : F, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → f x = c) {x : S → E} (hx : Continuous x) :
    ∃ U : E → (S →ᵇ F), ∀ a s, U a s = f (x s+a) := by
  obtain ⟨M,hM⟩ := bound hf.continuous he
  exact ⟨fun a => boundedMap (fun s => f (x s+a)) (hf.continuous.comp
    (hx.add continuous_const)) M (fun _ => hM _),fun _ _ => rfl⟩

private theorem derivative {f : E → F} (hf : ContDiff ℝ ∞ f)
    (he : ∃ c : F, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → f x = c)
    {x : S → E} {U : E → (S →ᵇ F)} {V : E → (S →ᵇ (E →L[ℝ] F))}
    (hu : ∀ a s, U a s = f (x s+a)) (hv : ∀ a s, V a s = fderiv ℝ f (x s+a)) (a : E) :
    HasFDerivAt U (evalMap (V a)) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hm⟩ := Metric.uniformContinuous_iff.mp (uniform_derivative hf he) ε hε
  filter_upwards [Metric.ball_mem_nhds (0:E) hδ] with h hh
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg h))).mpr
  intro s
  let z := x s+a
  have he' (w : E) (hw : w ∈ Metric.ball z δ) :
      ‖fderiv ℝ f w - fderiv ℝ f z‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hm hw).le
  have hmem : z+h ∈ Metric.ball z δ := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    simpa only [Metric.mem_ball,dist_zero_right] using hh
  have hbound := (convex_ball z δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun w _ => hf.differentiable (by simp) w) he' (Metric.mem_ball_self hδ) hmem
  rw [add_sub_cancel_left] at hbound
  change ‖U (a+h) s - U a s - evalMap (V a) h s‖ ≤ ε * ‖h‖
  rw [hu,hu,evalMap_apply,hv,← add_assoc]
  exact hbound

private theorem translate_order (n : ℕ) {x : S → E} (hx : Continuous x)
    {G : Type (max u v)} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} (hf : ContDiff ℝ ∞ f) (he : ∃ c : G, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → f x = c)
    {U : E → (S →ᵇ G)} (hu : ∀ a s, U a s = f (x s+a)) :
    ContDiff ℝ n U := by
  induction n generalizing G with
  | zero =>
    have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    obtain ⟨V,hv⟩ := translate_exists hd ⟨0,derivative_tail he⟩ hx
    have hdU : Differentiable ℝ U := fun a => (derivative hf he hu hv a).differentiableAt
    simpa only [Nat.cast_zero,contDiff_zero] using hdU.continuous
  | succ n ih =>
    have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    obtain ⟨V,hv⟩ := translate_exists hd ⟨0,derivative_tail he⟩ hx
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_hasFDerivAt.mpr
      ⟨evalMap ∘ V,?_, derivative hf he hu hv⟩
    exact (evalMap (E := E) (F := G) (S := S)).contDiff.comp (ih hd ⟨0,derivative_tail he⟩ hv)

end Translation

open Translation

/-- Translation of an eventually constant smooth coefficient is smooth into
bounded continuous functions with the uniform norm. -/
theorem smoothTranslation [FiniteDimensional ℝ E] (f : E → F) (hf : ContDiff ℝ ∞ f)
    (he : ∃ c : F, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → f x = c) {x : S → E} (hx : Continuous x) :
    SmoothBoundedFamily (fun a : E => fun s : S => f (x s+a)) := by
  obtain ⟨U,hu⟩ := translate_exists hf he hx
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  obtain ⟨V,hv⟩ := translate_exists hd ⟨0,derivative_tail he⟩ hx
  have hs : ContDiff ℝ ∞ V :=
    contDiff_infty.mpr fun n => translate_order n hx hd ⟨0,derivative_tail he⟩ hv
  have heq : fderiv ℝ U = evalMap ∘ V := funext fun a => (derivative hf he hu hv a).fderiv
  refine ⟨U,contDiff_infty_iff_fderiv.mpr ⟨fun a => (derivative hf he hu hv a).differentiableAt,?_⟩,hu⟩
  rw [heq]
  exact evalMap.contDiff.comp hs

namespace Translation

private theorem slopeBound {s : S → E} (hs : ∀ p, ‖s p‖ ≤ 1)
    (U : (S × ℝ) →ᵇ (E →L[ℝ] F)) (p : S) :
    ‖∫ t in (0:ℝ)..1, U (p,t) (s p)‖ ≤ ‖U‖ := by
  have hm (t : ℝ) (_ : t ∈ uIoc (0:ℝ) 1) : ‖U (p,t) (s p)‖ ≤ ‖U‖ :=
    ((U (p,t)).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hs p)).trans (U.norm_coe_le_norm _))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => U (p,t) (s p)) hm

private def integrateSlope {s : S → E} (hc : Continuous s) (hs : ∀ p, ‖s p‖ ≤ 1) :
    ((S × ℝ) →ᵇ (E →L[ℝ] F)) →L[ℝ] (S →ᵇ F) := by
  let B (U : (S × ℝ) →ᵇ (E →L[ℝ] F)) : S →ᵇ F :=
    boundedMap (fun p => ∫ t in (0:ℝ)..1, U (p,t) (s p))
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
         (f := fun p t => U (p,t) (s p)) (μ := volume)
         (U.continuous.clm_apply (hc.comp continuous_fst)) 0 1) ‖U‖ (slopeBound hs U)
  have hint (U : (S × ℝ) →ᵇ (E →L[ℝ] F)) (p : S) :
      IntervalIntegrable (fun t => U (p,t) (s p)) volume 0 1 :=
    ((U.continuous.comp (continuous_const.prodMk continuous_id)).clm_apply
       continuous_const).intervalIntegrable 0 1
  let L : ((S × ℝ) →ᵇ (E →L[ℝ] F)) →ₗ[ℝ] (S →ᵇ F) :=
    { toFun := B
      map_add' := fun f g => BoundedContinuousFunction.ext fun p =>
        intervalIntegral.integral_add (hint f p) (hint g p)
      map_smul' := fun c f => BoundedContinuousFunction.ext fun p =>
        intervalIntegral.integral_smul c (fun t => f (p,t) (s p)) }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (σ := RingHom.id ℝ)
    (E := (S × ℝ) →ᵇ (E →L[ℝ] F)) (F := S →ᵇ F) L 1 ?_
  intro U
  rw [one_mul]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg U)).mpr
  exact slopeBound hs U

private lemma integrateSlope_apply {s : S → E} (hc : Continuous s) (hs : ∀ p, ‖s p‖ ≤ 1)
    (U : (S × ℝ) →ᵇ (E →L[ℝ] F)) (p : S) :
    integrateSlope hc hs U p = ∫ t in (0:ℝ)..1, U (p,t) (s p) := rfl

end Translation

/-- Simultaneous translation of the two arguments keeps a normalized difference
smooth for the uniform norm, even when the separation has no positive lower bound. -/
theorem smoothDifference [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (f : E → F) (hf : ContDiff ℝ ∞ f)
    (he : ∃ c : F, ∃ T : ℝ, ∀ x, T ≤ ‖x‖ → f x = c)
    {x y : S → E} {d : S → ℝ} (hx : Continuous x) (hy : Continuous y)
    (hd : Continuous d) (hp : ∀ p, 0 < d p) (hxy : ∀ p, ‖x p-y p‖ ≤ d p) :
    SmoothBoundedFamily (fun a : E => fun p : S => (d p)⁻¹ • (f (x p+a)-f (y p+a))) := by
  let := FiniteDimensional.completeSpace ℝ F
  let s (p : S) := (d p)⁻¹ • (x p-y p)
  have hc : Continuous s := (hd.inv₀ (fun p => (hp p).ne')).smul (hx.sub hy)
  have hs (p : S) : ‖s p‖ ≤ 1 := by
    unfold s
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hp p)), inv_mul_le_iff₀ (hp p),
      mul_one]
    exact hxy p
  let z (q : S × ℝ) := y q.1 + q.2 • (x q.1 - y q.1)
  have hz : Continuous z :=
    (hy.comp continuous_fst).add (continuous_snd.smul ((hx.sub hy).comp continuous_fst))
  have hd' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  obtain ⟨V,hV,heval⟩ := smoothTranslation (fderiv ℝ f) hd' ⟨0,derivative_tail he⟩ hz
  refine ⟨(integrateSlope (F := F) hc hs) ∘ V,
    (integrateSlope (F := F) hc hs).contDiff.comp hV, ?_⟩
  intro a p
  rw [Function.comp_apply, integrateSlope_apply]
  simp_rw [heval]
  let g := fun t : ℝ => z (p,t) + a
  have hg (t : ℝ) : HasDerivAt g (x p-y p) t := by
    simpa only [one_smul] using
      ((((hasDerivAt_id' t).smul_const (x p-y p)).const_add (y p)).add_const a)
  have hD (t : ℝ) : HasDerivAt (f ∘ g) (fderiv ℝ f (g t) (x p-y p)) t :=
    (hf.differentiable (by simp) (g t)).hasFDerivAt.comp_hasDerivAt t (hg t)
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hI : IntervalIntegrable (fun t => fderiv ℝ f (g t) (x p-y p)) volume 0 1 :=
    ((hd'.continuous.comp hgc).clm_apply continuous_const).intervalIntegrable 0 1
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ g)
    (fun t _ => hD t) hI
  change (∫ t in (0:ℝ)..1, fderiv ℝ f (g t) ((d p)⁻¹ • (x p-y p))) = _
  simp_rw [map_smul]
  rw [intervalIntegral.integral_smul,hft]
  simp [g,z,add_comm]

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
