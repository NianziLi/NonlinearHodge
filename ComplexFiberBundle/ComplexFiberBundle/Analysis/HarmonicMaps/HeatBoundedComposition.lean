import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff NNReal BoundedContinuousFunction
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 250000

variable {X : Type*} [TopologicalSpace X] {E F A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A]


section Application

omit [FiniteDimensional ℝ E] in
private theorem fields_bound (g : X →ᵇ (E →L[ℝ] F)) (u : X →ᵇ E) (p : X) :
    ‖g p (u p)‖ ≤ ‖g‖ * ‖u‖ :=
  ((g p).le_opNorm _).trans (mul_le_mul (g.norm_coe_le_norm p)
    (u.norm_coe_le_norm p) (norm_nonneg _) (norm_nonneg _))

/-- Evaluation of a bounded field of linear maps on a bounded field of inputs. -/
def fieldApplication : (X →ᵇ (E →L[ℝ] F)) →L[ℝ] (X →ᵇ E) →L[ℝ] (X →ᵇ F) := by
  let φ (g : X →ᵇ (E →L[ℝ] F)) (u : X →ᵇ E) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun p => g p (u p))
      (g.continuous.clm_apply u.continuous) (‖g‖ * ‖u‖) (fields_bound g u)
  let L : (X →ᵇ (E →L[ℝ] F)) →ₗ[ℝ] (X →ᵇ E) →ₗ[ℝ] (X →ᵇ F) :=
    { toFun := fun g =>
        { toFun := φ g
          map_add' := fun u v => BoundedContinuousFunction.ext fun p => map_add (g p) (u p) (v p)
          map_smul' := fun a u => BoundedContinuousFunction.ext fun p => map_smul (g p) a (u p) }
      map_add' := fun g h => LinearMap.ext fun u => BoundedContinuousFunction.ext fun p => rfl
      map_smul' := fun a g => LinearMap.ext fun u => BoundedContinuousFunction.ext fun p => rfl }
  refine L.mkContinuous₂ 1 ?_
  intro g u
  rw [one_mul]
  exact (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg g) (norm_nonneg u))).mpr
    (fields_bound g u)

end Application

omit [NormedSpace ℝ F] in
private theorem field_comp_exists (f : E → F) (hf : Continuous f) (u : X →ᵇ E) :
    ∃ C : ℝ, ∀ p, ‖f (u p)‖ ≤ C := by
  obtain ⟨C,h⟩ := (isCompact_closedBall (0:E) ‖u‖).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun p => h _ (by rw [mem_closedBall,dist_zero_right]; exact u.norm_coe_le_norm p)⟩

def fieldComposition (f : E → F) (hf : Continuous f) (u : X →ᵇ E) : X →ᵇ F :=
  BoundedContinuousFunction.ofNormedAddCommGroup (f ∘ u) (hf.comp u.continuous)
    (field_comp_exists f hf u).choose (field_comp_exists f hf u).choose_spec

omit [NormedSpace ℝ F] in
@[simp] theorem fieldComposition_apply (f : E → F) (hf : Continuous f)
    (u : X →ᵇ E) (x : X) : fieldComposition f hf u x = f (u x) := rfl

theorem fieldComposition_hasFDerivAt (f : E → F) (hf : ContDiff ℝ ∞ f) (u : X →ᵇ E) :
    HasFDerivAt (fieldComposition f hf.continuous)
      (fieldApplication (fieldComposition (fderiv ℝ f) (hf.continuous_fderiv (by simp)) u)) u := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let K := closedBall (0 : E) (‖u‖ + 1)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hc := hK.uniformContinuousOn_of_continuous (hf.continuous_fderiv (by simp)).continuousOn
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hc ε hε
  let r := min δ 1
  have hr : 0 < r := lt_min hδ zero_lt_one
  filter_upwards [Metric.ball_mem_nhds u hr] with v hv
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg _))).mpr fun p => ?_
  change ‖f (v p) - f (u p) - (fderiv ℝ f (u p)) (v p - u p)‖ ≤ ε * ‖v-u‖
  have hx : u p ∈ K := by
    unfold K
    rw [mem_closedBall,dist_zero_right]
    exact (u.norm_coe_le_norm p).trans (le_add_of_nonneg_right zero_le_one)
  have hy : v p ∈ ball (u p) r := (BoundedContinuousFunction.dist_coe_le_dist p).trans_lt hv
  have hg (z : E) (hz : z ∈ ball (u p) r) : ‖fderiv ℝ f z - fderiv ℝ f (u p)‖ ≤ ε := by
    rw [← dist_eq_norm]
    have hz' := lt_min_iff.mp (mem_ball.mp hz)
    have hzk : z ∈ K := by
      apply mem_closedBall.mpr
      have hh := dist_triangle_right z 0 (u p)
      rw [dist_zero_left] at hh
      linarith [u.norm_coe_le_norm p,hz'.2]
    exact (h z hzk (u p) hx hz'.1).le
  exact ((convex_ball (u p) r).norm_image_sub_le_of_norm_fderiv_le'
    (fun y _ => hf.differentiable (by simp) y) hg (mem_ball_self hr) hy).trans
      (mul_le_mul_of_nonneg_left ((v-u).norm_coe_le_norm p) hε.le)

universe u v
private theorem fieldComposition_order {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] (n : ℕ) :
    ∀ {V : Type (max u v)} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (f : U → V) (hf : ContDiff ℝ ∞ f),
      ContDiff ℝ (n : ℕ∞ω) (fieldComposition (X:=X) f hf.continuous) := by
  induction n with
  | zero =>
    intro V _ _ f hf
    have hd : Differentiable ℝ (fieldComposition (X:=X) f hf.continuous) :=
      fun u => (fieldComposition_hasFDerivAt f hf u).differentiableAt
    simpa using hd.continuous
  | succ n ih =>
    intro V _ _ f hf
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun u => (fieldComposition_hasFDerivAt f hf u).differentiableAt,by simp,?_⟩
    have h₁ := hf.continuous_fderiv (by simp)
    have he : fderiv ℝ (fieldComposition (X:=X) f hf.continuous) =
        fieldApplication ∘ fieldComposition (fderiv ℝ f) h₁ :=
      funext fun u => (fieldComposition_hasFDerivAt f hf u).fderiv
    rw [he]
    have h₂ : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    exact fieldApplication.contDiff.comp (ih (fderiv ℝ f) h₂)

/-- Smooth superposition on bounded continuous functions, with no
compactness or countability required of the parameter space. -/
theorem fieldComposition_smooth (f : E → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fieldComposition (X:=X) f hf.continuous) := by
  let g := fun x => (x,f x)
  have hg : ContDiff ℝ ∞ g := contDiff_id.prodMk hf
  let L := (ContinuousLinearMap.snd ℝ E F).compLeftContinuousBounded X
  have he : fieldComposition (X:=X) f hf.continuous =
      L ∘ fieldComposition g hg.continuous := by
    funext u
    exact BoundedContinuousFunction.ext fun p => rfl
  rw [he]
  apply L.contDiff.comp
  exact contDiff_infty.mpr fun n => fieldComposition_order n g hg

/-- Pair two bounded continuous fields by pointwise pairing. -/
def fieldPair : ((X →ᵇ E) × (X →ᵇ F)) →L[ℝ] (X →ᵇ E × F) :=
  ((ContinuousLinearMap.inl ℝ E F).compLeftContinuousBounded X).coprod
    ((ContinuousLinearMap.inr ℝ E F).compLeftContinuousBounded X)

omit [FiniteDimensional ℝ E] in
theorem fieldPair_apply (u : X →ᵇ E) (v : X →ᵇ F) (p : X) :
    fieldPair (u,v) p = (u p,v p) := by
  change (u p,(0:F)) + ((0:E),v p) = _
  simp

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
