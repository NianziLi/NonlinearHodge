import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatRiemannianCharts

/-!
# Pulling back the metric Laplacian

The metric trace of the Hessian of a vector-valued function is independent
of the orthonormal frame. A local isometry carries its Levi-Civita correction
to the one in the new coordinates.
-/
noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
open CompactRealFormMetricDescent Parabolic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Spatial Laplacian with the drift written as the negative trace
of the metric Christoffel symbols. The range is a flat normed space. -/
def metricLaplacian (g : E → Bil E) (f : E → F) (x : E)
    (c : Fin (Module.finrank ℝ E) → E) : F :=
  (∑ i, fderiv ℝ (fderiv ℝ f) x (c i) (c i)) +
    fderiv ℝ f x (-(∑ i, metricChristoffel g x (c i) (c i)))

private def metricHessian (g : E → Bil E) (f : E → F) (x : E) :
    E →ₗ[ℝ] E →ₗ[ℝ] F :=
  LinearMap.mk₂ ℝ (fun a b => fderiv ℝ (fderiv ℝ f) x a b -
      fderiv ℝ f x (metricChristoffel g x a b))
    (by intros; simp only [map_add,add_apply,add_sub_add_comm])
    (by intros; simp only [map_smul,smul_apply,smul_sub])
    (by intros; simp only [map_add,add_sub_add_comm])
    (by intros; simp only [map_smul,smul_sub])

private lemma laplacian_trace (g : E → Bil E) (f : E → F) (x : E)
    (c : Fin (Module.finrank ℝ E) → E) :
    metricLaplacian g f x c = ∑ i, metricHessian g f x (c i) (c i) := by
  simp only [metricLaplacian, metricHessian, LinearMap.mk₂_apply,
    Finset.sum_sub_distrib, map_sum, map_neg, ← sub_eq_add_neg]

private lemma frame_symmetric {g : E → Bil E} {x : E}
    {c : Fin (Module.finrank ℝ E) → E} (hc : SpatialFrame g x c) (a b : E) :
    g x a b = g x b a := by
  calc
    g x a b = g x a (∑ i, g x b (c i) • c i) := congrArg (g x a) (hc.expand b).symm
    _ = g x b (∑ i, g x a (c i) • c i) := by
      simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = g x b a := congrArg (g x b) (hc.expand a)

/-- The trace used in the metric Laplacian does not depend on the chosen
orthonormal frame. -/
theorem metricLaplacian_frame {g : E → Bil E} {x : E}
    {c d : Fin (Module.finrank ℝ E) → E} (f : E → F)
    (hc : SpatialFrame g x c) (hd : SpatialFrame g x d) :
    metricLaplacian g f x c = metricLaplacian g f x d := by
  let H := fun _ : E × ℝ => metricHessian g f x
  have hs := frame_symmetric hc
  have hi := hc.metricInvertible hs
  rw [laplacian_trace, laplacian_trace]
  exact (spatialTrace_eq_frame g x c H (x,0) c hs hc hc hi).symm.trans
    (spatialTrace_eq_frame g x c H (x,0) d hs hc hd hi)

private theorem lapDiffNear {f : E → F} {x : E} (h : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  have h1 : ContDiffAt ℝ 1 f x := h.of_le (by norm_num)
  filter_upwards [h1.eventually (by simp)] with y hy using hy.differentiableAt (by simp)

private theorem lapSecondComp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {x : E}
    (hg : ContDiffAt ℝ 2 g (f x)) (hf : ContDiffAt ℝ 2 f x) (a b : E) :
    fderiv ℝ (fderiv ℝ (g ∘ f)) x a b =
      fderiv ℝ g (f x) (fderiv ℝ (fderiv ℝ f) x a b) +
      fderiv ℝ (fderiv ℝ g) (f x) (fderiv ℝ f x a) (fderiv ℝ f x b) := by
  have he : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x] fun y => (fderiv ℝ g (f y)).comp (fderiv ℝ f y) := by
    filter_upwards [lapDiffNear hf, hf.continuousAt.eventually (lapDiffNear hg)] with y fy gy
    exact fderiv_comp y gy fy
  have dg := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have df := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h := (dg.hasFDerivAt.comp x (hf.differentiableAt (by simp)).hasFDerivAt).clm_comp
    df.hasFDerivAt
  rw [he.fderiv_eq]
  exact congrArg (fun D : E →L[ℝ] E →L[ℝ] G => D a b) h.fderiv

variable [FiniteDimensional ℝ E]

/-- Pullback under a spatial local isometry. The frames supply
nondegeneracy and symmetry of both metrics at the points in question.
Only two derivatives of the function are needed. -/
theorem metricLaplacian_pullback {g h : E → Bil E} {φ : E → E} {x : E}
    {c d : Fin (Module.finrank ℝ E) → E} {f : E → F}
    (hφ : ContDiffAt ℝ ∞ φ x) (hg : ContDiffAt ℝ ∞ g x)
    (hh : ContDiffAt ℝ ∞ h (φ x))
    (hm : ∀ᶠ t in 𝓝 x, ∀ v w, g t v w = h (φ t) (fderiv ℝ φ t v) (fderiv ℝ φ t w))
    (hc : SpatialFrame g x c) (hd : SpatialFrame h (φ x) d)
    (hf : ContDiffAt ℝ 2 f (φ x)) :
    metricLaplacian g (f ∘ φ) x c = metricLaplacian h f (φ x) d := by
  have hi := hc.metricInvertible (frame_symmetric hc)
  have hj := hd.metricInvertible (frame_symmetric hd)
  have hD : Function.Injective (fderiv ℝ φ x) := by
    intro a b hab
    apply hi.injective
    apply ContinuousLinearMap.ext
    intro r
    rw [hm.self_of_nhds a r, hm.self_of_nhds b r, hab]
  have hS : Function.Surjective (fderiv ℝ φ x) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ φ x).toLinearMap)).mp hD
  let e := fun i => fderiv ℝ φ x (c i)
  have he : SpatialFrame h (φ x) e := by
    refine ⟨fun i => (hm.self_of_nhds _ _).symm.trans (hc.unit i),
      fun i j hij => (hm.self_of_nhds _ _).symm.trans (hc.orth i j hij), ?_⟩
    intro a
    obtain ⟨b,rfl⟩ := hS a
    have hbc := congrArg (fderiv ℝ φ x) (hc.expand b)
    simpa only [hm.self_of_nhds, map_sum, map_smul, e] using hbc
  have hΓ (a : E) :
      fderiv ℝ (fderiv ℝ φ) x a a - fderiv ℝ φ x (metricChristoffel g x a a) =
        -(metricChristoffel h (φ x) (fderiv ℝ φ x a) (fderiv ℝ φ x a)) := by
    have h₂ := (hφ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hs := tangentChange_spray_of_metric
      (g := g) (h := h) (Γ := metricChristoffel g) (Γ' := metricChristoffel h)
      (f := φ) (p := (x,a))
      (hg.differentiableAt (by simp)) (hh.differentiableAt (by simp))
      (hφ.differentiableAt (by simp)) h₂ hm (frame_symmetric hd) hj.injective hS
      (hφ.isSymmSndFDerivAt (by simp)) (isMetricChristoffelAt_metricChristoffel hi)
      (isMetricChristoffelAt_metricChristoffel hj)
    rw [tangentChange_sprayInChart _ (hφ.differentiableAt (by simp)) h₂] at hs
    exact congrArg Prod.snd hs
  refine Eq.trans ?_ (metricLaplacian_frame f he hd)
  rw [laplacian_trace, laplacian_trace]
  apply Finset.sum_congr rfl
  intro i _
  simp only [metricHessian, LinearMap.mk₂_apply, e]
  rw [lapSecondComp hf (hφ.of_le (by simp)),
    fderiv_comp x (hf.differentiableAt (by norm_num)) (hφ.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, add_sub_right_comm, ← map_sub, hΓ, map_neg,
    add_comm, sub_eq_add_neg]

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
