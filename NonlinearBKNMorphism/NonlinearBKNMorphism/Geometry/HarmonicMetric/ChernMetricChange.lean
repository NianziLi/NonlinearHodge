import NonlinearBKNMorphism.Cohomology.Sections.ChernDegree

/-!
# Change of Hermitian metric on a holomorphic line bundle

The difference of the connection forms descends because the two
transition laws have the same inhomogeneous term. Its normalized
imaginary part is a single real primitive on the manifold.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.Line.Atlas

open Complex Filter Topology Set Coupling.Global
open scoped Manifold ContDiff

variable {B M : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace M] [ChartedSpace B M]
    (L K : Atlas B M) (hU : L.U = K.U) (hg : L.g = K.g)

include hU hg in
theorem metric_difference_overlap {i j s : M} (hi : s ∈ L.U i) (hj : s ∈ L.U j) :
    L.A i s - K.A i s = L.A j s - K.A j s := by
  apply ContinuousLinearMap.ext
  intro v
  have h₁ := L.transition hi hj v
  have h₂ := K.transition (by rwa [← hU] : s ∈ K.U i) (by rwa [← hU] : s ∈ K.U j) v
  rw [← hg] at h₂
  apply mul_left_cancel₀ (L.g_ne hi hj)
  change L.g i j s * (L.A i s v - K.A i s v) = L.g i j s * (L.A j s v - K.A j s v)
  rw [mul_sub, mul_sub, ← h₁, ← h₂, add_sub_add_left_eq_sub]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def realChern : (E →L[ℝ] ℂ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (-(2 * Real.pi)⁻¹) • (ContinuousLinearMap.compL ℝ E ℂ ℝ) imCLM

/-- The metric transgression one-form. -/
def metricPrimitive (s : M) : B →L[ℝ] ℝ := realChern (L.A s s - K.A s s)

include hU hg in
theorem metricPrimitive_local {i s : M} (hi : s ∈ L.U i) :
    L.metricPrimitive K s = realChern (L.A i s - K.A i s) := by
  rw [metricPrimitive, L.metric_difference_overlap K hU hg (L.center _) hi]

private theorem realChern_d {F G : E → E →L[ℝ] ℂ} {x : E}
    (hf : ContDiffAt ℝ ∞ F x) (hg : ContDiffAt ℝ ∞ G x) (v w : E) :
    extDeriv (asOne ∘ (realChern ∘ (F - G))) x ![v,w] =
      -(2 * Real.pi)⁻¹ * ((fderiv ℝ F x v w - fderiv ℝ F x w v).im -
        (fderiv ℝ G x v w - fderiv ℝ G x w v).im) := by
  have hd := realChern.hasFDerivAt.comp x
    ((hf.differentiableAt (by simp)).hasFDerivAt.sub (hg.differentiableAt (by simp)).hasFDerivAt)
  rw [extDeriv_asOne hd.differentiableAt, hd.fderiv]
  change -(2 * Real.pi)⁻¹ * (fderiv ℝ F x v w - fderiv ℝ G x v w).im -
    -(2 * Real.pi)⁻¹ * (fderiv ℝ F x w v - fderiv ℝ G x w v).im = _
  simp only [sub_im]
  ring

variable [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 M]

include hU hg in
theorem metricPrimitive_spec : PrimitiveOf (L.metricPrimitive K) (L.c₁ - K.c₁) := by
  intro n p U ho hp
  have h (x : Fin n → ℝ) (hx : x ∈ U) :
      ContDiffAt ℝ ∞ (plotOne (L.metricPrimitive K) p) x ∧
      extDeriv (asOne ∘ plotOne (L.metricPrimitive K) p) x = plot (L.c₁ - K.c₁) p x := by
    let i := p x
    have hi : p x ∈ L.U i := L.center _
    have hj : p x ∈ K.U i := by rwa [← hU]
    obtain ⟨hf,df⟩ := L.curvature p U ho hp i x hx hi
    obtain ⟨hk,dk⟩ := K.curvature p U ho hp i x hx hj
    have he : plotOne (L.metricPrimitive K) p =ᶠ[𝓝 x] realChern ∘ (L.pull i p - K.pull i p) := by
      filter_upwards [(hp.continuousOn.continuousAt (ho.mem_nhds hx)).eventually
        ((L.opened i).eventually_mem hi)] with y hy
      apply ContinuousLinearMap.ext
      intro v
      change L.metricPrimitive K (p y) (D _ B p y v) = _
      rw [L.metricPrimitive_local K hU hg hy]
      rfl
    refine ⟨(realChern.contDiff.contDiffAt.comp x (hf.sub hk)).congr_of_eventuallyEq he,
      two_ext ?_⟩
    intro v w
    have he' : asOne ∘ plotOne (L.metricPrimitive K) p =ᶠ[𝓝 x]
        asOne ∘ (realChern ∘ (L.pull i p - K.pull i p)) := he.fun_comp asOne
    rw [he'.extDeriv_eq, realChern_d hf hk, df, dk]
    change _ = plot L.c₁ p x ![v,w] - plot K.c₁ p x ![v,w]
    field_simp
    ring
  exact ⟨fun x hx => (h x hx).1.contDiffWithinAt,fun x hx => (h x hx).2⟩

/-- The first Chern class does not depend on the Hermitian metric. -/
theorem c₁_metric_exact (hU : L.U = K.U) (hg : L.g = K.g) :
    ExactTwo (L.c₁ - K.c₁) :=
  ⟨L.metricPrimitive K, L.metricPrimitive_spec K hU hg⟩

end NonlinearBKNMorphism.Bochner.Line.Atlas
