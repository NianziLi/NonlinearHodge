import NonlinearBKNMorphism.Geometry.Linearization.FlatTangent

/-!
The descended covariant derivative is linear in the tangent vector,
additive in the section, and satisfies the complex Leibniz rule.
-/

noncomputable section
open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.HarmonicMetric.AdaptedAtlas

variable {S ι B E : Type*} [TopologicalSpace S]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (A : AdaptedAtlas S ι B E) {i j : ι} {s : S}

set_option maxHeartbeats 900000


theorem coefficients_add (σ τ : ∀ x, A.verticalBundle.Fiber x) (i : ι) :
    A.coefficients (σ + τ) i = A.coefficients σ i + A.coefficients τ i := by
  funext t
  let x := (A.baseChart i).symm t
  exact map_add (A.verticalBundle.coordChange (A.indexAt x) i x) (σ x) (τ x)

theorem coefficients_smul (f : S → ℂ) (σ : ∀ x, A.verticalBundle.Fiber x) (i : ι) :
    A.coefficients (fun x => f x • σ x) i =
      (f ∘ (A.baseChart i).symm) • A.coefficients σ i := by
  funext t
  let x := (A.baseChart i).symm t
  exact map_smul (A.verticalBundle.coordChange (A.indexAt x) i x) (f x) (σ x)

variable [ChartedSpace B S] [CompleteSpace E] (σ τ : ∀ x, A.verticalBundle.Fiber x)

/-- Additivity on differentiable germs. -/
theorem covariant_add (hσ : A.SectionDiffAt σ s) (hτ : A.SectionDiffAt τ s) (v : B) :
    A.covariant (σ + τ) s v = A.covariant σ s v + A.covariant τ s v := by
  let i := A.indexAt s
  change A.frameCovariant (σ + τ) i s v =
    A.frameCovariant σ i s v + A.frameCovariant τ i s v
  unfold frameCovariant
  rw [coefficients_add, fderiv_add (hσ i (A.covers s)) (hτ i (A.covers s))]
  simp only [Pi.add_apply,add_apply,map_add]
  abel

/-- Leibniz rule in the actual base chart at s. -/
theorem covariant_smul (f : S → ℂ) (hσ : A.SectionDiffAt σ s)
    (hf : DifferentiableAt ℝ (f ∘ (A.baseChart (A.indexAt s)).symm) (A.baseChart (A.indexAt s) s))
    (v : B) :
    let i := A.indexAt s
    A.covariant (fun x => f x • σ x) s v = f s • A.covariant σ s v +
      fderiv ℝ (f ∘ (A.baseChart i).symm) (A.baseChart i s) (A.velocity i s v) • σ s := by
  let i := A.indexAt s
  let g := f ∘ (A.baseChart i).symm
  have hg : g (A.baseChart i s) = f s := congrArg f ((A.baseChart i).left_inv (A.covers s))
  have hs : A.coefficients σ i (A.baseChart i s) = σ s :=
    (A.coefficients_at σ (A.covers s)).trans
      (A.verticalBundle.coordChange_self i s (A.covers s) (σ s))
  change A.frameCovariant (fun x => f x • σ x) i s v = f s • A.frameCovariant σ i s v +
    fderiv ℝ g (A.baseChart i s) (A.velocity i s v) • (show E from σ s)
  unfold frameCovariant
  have hv : (g • A.coefficients σ i) (A.baseChart i s) = f s • (show E from σ s) := by
    change g (A.baseChart i s) • (A.coefficients σ i (A.baseChart i s)) = _
    rw [hg,hs]
  have hf' : DifferentiableAt ℝ g (A.baseChart i s) := hf
  have dg := fderiv_smul hf' (hσ i (A.covers s))
  rw [coefficients_smul, dg]
  rw [hv,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,hs,hg,map_smul,smul_add]
  abel

omit [ChartedSpace B S] in
theorem flatMatrix_linear (h : A.LinearHarmonic) (hi : s ∈ (A.baseChart i).source) :
    IsLinearMap ℝ (fun v => A.flatMatrix i v (A.baseChart i s)) := by
  let t := A.baseChart i s
  have ht := h.localEquations i t ((A.baseChart i).map_source hi)
  obtain ⟨da,ds⟩ := ht.connectionLinear
  obtain ⟨ta,ts⟩ := ht.type10
  constructor
  · intro v w
    unfold flatMatrix
    rw [da v w,ta v w,map_add]
    abel
  · intro a v
    have hm : (A.data i).higgs (a • v) t = a • (A.data i).higgs v t := by
      simpa only [Complex.coe_smul] using ts (a : ℂ) v
    unfold flatMatrix
    have ha : ContinuousLinearMap.adjoint (a • (A.data i).higgs v t) =
        a • ContinuousLinearMap.adjoint ((A.data i).higgs v t) := by
      rw [← Complex.coe_smul, map_smulₛₗ]
      simp
    rw [ds a v,hm,ha,smul_sub,smul_sub]

theorem covariant_linear (h : A.LinearHarmonic) (s : S) :
    IsLinearMap ℝ (A.covariant σ s) := by
  let i := A.indexAt s
  obtain ⟨ha,hm⟩ := A.flatMatrix_linear h (A.covers s)
  change IsLinearMap ℝ (A.frameCovariant σ i s)
  constructor
  · intro v w
    unfold frameCovariant
    rw [map_add,map_add,ha,add_apply]
    abel
  · intro a v
    unfold frameCovariant
    rw [map_smul,map_smul,hm,smul_apply,smul_add]

end NonlinearBKNMorphism.HarmonicMetric.AdaptedAtlas
