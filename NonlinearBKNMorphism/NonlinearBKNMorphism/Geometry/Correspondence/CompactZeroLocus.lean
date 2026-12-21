import NonlinearBKNMorphism.Geometry.Correspondence.CompactConjugation
import NonlinearBKNMorphism.Geometry.Correspondence.TangentInjection

/-!
# Real points in a holomorphic chart

Reflection of the entire parametrization across a real form produces
a holomorphic map which agrees with the second parametrization on the
real form. The identity theorem on affine complex lines gives equality
everywhere. Local injectivity then detects the real points near zero.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian.CompactConjugation

open Filter Set
open scoped Topology
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {T : Submodule ℝ E} (h : CompactConjugation T)
    {f g : E → V} {σ : V →ₗ⋆[ℂ] V}

theorem fixed_iff {x : E} : h.conjugation x = x ↔ x ∈ T := by
  refine ⟨fun hx => ?_, h.fixed⟩
  obtain ⟨a,b,ha,hb,rfl⟩ := h.split x
  rw [map_add,map_smulₛₗ,h.fixed ha,h.fixed hb,Complex.conj_I,neg_smul] at hx
  have hz : Complex.I • b = 0 := by
    apply smul_right_injective E (two_ne_zero : (2 : ℂ) ≠ 0)
    change (2 : ℂ) • (Complex.I • b) = (2 : ℂ) • (0 : E)
    rw [two_smul,smul_zero]
    exact (congrArg (· + Complex.I • b) (add_left_cancel hx).symm).trans (neg_add_cancel _)
  rwa [hz,add_zero]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ V]

private theorem conjugate_continuous (σ : V →ₗ⋆[ℂ] V) : Continuous σ := by
  let R : V →ₗ[ℝ] V :=
    { toFun := σ
      map_add' := map_add σ
      map_smul' := by
        intro c v
        change σ (c • v) = c • σ v
        rw [← Complex.coe_smul,map_smulₛₗ,Complex.conj_ofReal,Complex.coe_smul] }
  exact R.continuous_of_finiteDimensional

omit [FiniteDimensional ℂ E] in
include h in
theorem real_form_unique (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (he : ∀ x ∈ T, g x = f x) (x : E) : g x = f x := by
  let _ := FiniteDimensional.completeSpace ℂ V
  obtain ⟨a,b,ha,hb,rfl⟩ := h.split x
  let ℓ : ℂ → E := fun z => a + z • b
  have hℓ : Differentiable ℂ ℓ := (differentiable_const _).add
    (differentiable_id.smul_const b)
  have hf' : AnalyticOnNhd ℂ (f ∘ ℓ) univ := fun z _ => (hf.comp hℓ).analyticAt z
  have hg' : AnalyticOnNhd ℂ (g ∘ ℓ) univ := fun z _ => (hg.comp hℓ).analyticAt z
  have ht : Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have hz : ∃ᶠ z in 𝓝[≠] (0 : ℂ), (g ∘ ℓ) z = (f ∘ ℓ) z := by
    apply ht.frequently
    apply Eventually.frequently
    exact Eventually.of_forall fun t => he _ (by
      change a + (t : ℂ) • b ∈ T
      rw [Complex.coe_smul]
      exact T.add_mem ha (T.smul_mem t hb))
  exact hg'.eqOn_of_preconnected_of_frequently_eq hf' isPreconnected_univ
    (mem_univ _) hz (mem_univ Complex.I)

theorem reflection (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (he : ∀ x ∈ T, g x = σ (f x)) (x : E) :
    g x = σ (f (h.conjugation x)) := by
  let L : V →L⋆[ℂ] V := ⟨σ,conjugate_continuous σ⟩
  let R : E →L⋆[ℂ] E := ⟨h.conjugation,conjugate_continuous h.conjugation⟩
  have hd : Differentiable ℂ (L ∘ f ∘ R) :=
    fun z => DifferentiableAt.comp_semilinear₂ L R (hf (R z))
  apply h.real_form_unique hd hg _ x
  intro y hy
  change g y = σ (f (h.conjugation y))
  rw [h.fixed hy,he y hy]

include h

/-- Near a point of the real form, any injective germ detects membership
by comparison with the reflected map. -/
theorem eventually_mem_iff_of_injOn
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hσ : Function.Injective σ) (he : ∀ x ∈ T, g x = σ (f x))
    {a : E} (ha : a ∈ T) {U : Set E} (hu : U ∈ 𝓝 a) (hi : InjOn f U) :
    ∀ᶠ x in 𝓝 a, g x = σ (f x) ↔ x ∈ T := by
  have ht : Tendsto h.conjugation (𝓝 a) (𝓝 a) := by
    simpa only [h.fixed ha] using (conjugate_continuous h.conjugation).tendsto a
  filter_upwards [hu,ht hu] with x hx hy
  refine ⟨fun e => h.fixed_iff.mp (hi hy hx (hσ ?_)),he x⟩
  exact (h.reflection hf hg he x).symm.trans e

/-- In a nonsingular chart centered at zero, the real form is precisely
the locus cut out by the conjugate equations. -/
theorem eventually_mem_iff (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hd : Function.Injective (fderiv ℂ f 0)) (hσ : Function.Injective σ)
    (he : ∀ x ∈ T, g x = σ (f x)) :
    ∀ᶠ x in 𝓝 (0 : E), g x = σ (f x) ↔ x ∈ T := by
  let _ := FiniteDimensional.completeSpace ℂ E
  let _ := FiniteDimensional.completeSpace ℂ V
  let D := fderiv ℂ f 0
  obtain ⟨A,hA⟩ := LinearMap.exists_leftInverse_of_injective D.toLinearMap
    (LinearMap.ker_eq_bot.mpr hd)
  let L := A.toContinuousLinearMap
  have heq : L.comp D = (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) :=
    ContinuousLinearMap.ext fun v => DFunLike.congr_fun hA v
  have hs : ContDiffAt ℂ 1 f 0 :=
    (differentiableOn_analyticOnNhd isOpen_univ hf.differentiableOn _ (mem_univ _)).contDiffAt
  have hD : HasStrictFDerivAt f D 0 :=
    hs.hasStrictFDerivAt (hf 0).hasFDerivAt one_ne_zero
  have hl := L.hasStrictFDerivAt.comp 0 hD
  rw [heq] at hl
  let c := hl.toOpenPartialHomeomorph (L ∘ f)
  apply h.eventually_mem_iff_of_injOn hf hg hσ he T.zero_mem
    (c.open_source.mem_nhds hl.mem_toOpenPartialHomeomorph_source)
  intro x hx y hy hxy
  exact c.injOn hx hy (congrArg L hxy)

/-- Coordinatewise conjugation, in particular on the joint list of
matrix and inverse-matrix entries. -/
def coordinateConjugation (ι : Type*) : (ι → ℂ) →ₗ⋆[ℂ] (ι → ℂ) where
  toFun x i := starRingEnd ℂ (x i)
  map_add' x y := funext fun i => map_add (starRingEnd ℂ) (x i) (y i)
  map_smul' z x := funext fun i => map_mul (starRingEnd ℂ) z (x i)

omit h in
theorem coordinateConjugation_injective (ι : Type*) :
    Function.Injective (coordinateConjugation ι) := by
  intro x y e
  funext i
  exact (starRingEnd ℂ).injective (congrFun e i)

theorem eventually_mem_iff_coordinates {ι : Type*} [Fintype ι] {f g : E → ι → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hd : Function.Injective (fderiv ℂ f 0))
    (he : ∀ x ∈ T, ∀ i, g x i = starRingEnd ℂ (f x i)) :
    ∀ᶠ x in 𝓝 (0 : E), (∀ i, g x i = starRingEnd ℂ (f x i)) ↔ x ∈ T := by
  filter_upwards [h.eventually_mem_iff hf hg hd (coordinateConjugation_injective ι)
    (fun x hx => funext (he x hx))] with x hx
  exact (funext_iff.symm.trans hx)

end NonlinearBKNMorphism.Graphs.Hamiltonian.CompactConjugation
