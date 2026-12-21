import NonlinearBKNMorphism.Analysis.Schwarz.Local
import NonlinearBKNMorphism.Geometry.Correspondence.Integral
import NonlinearBKNMorphism.Analysis.Bochner.Energy
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative

/-!
# Multisections of the trivial family, Example 5.28

In product coordinates the vertical component of the actual differential
is the derivative of the second factor. No inverse to the differential
of the map to the base is needed, even at its branch points.
-/

noncomputable section

namespace NonlinearBKNMorphism.Subexamples.MultiSection

open MeasureTheory NonlinearHodge.PaperGeometry
open scoped Manifold

variable {M S Y E B : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]
    [TopologicalSpace S] [NormedAddCommGroup B] [NormedSpace ℂ B] [ChartedSpace B S]
    (π : M → S) (u : M → Y)

def graph (x : M) : S × Y := (π x, u x)

theorem vertical_derivative
    (hπ : MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,B) π)
    (hu : MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u) (x : M) (a : ℂ) :
    (mfderiv 𝓘(ℝ,ℂ) ((𝓘(ℝ,B)).prod 𝓘(ℝ,E)) (graph π u) x a : B × E).2 =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u x a := by
  have h := mfderiv_prodMk (hπ x) (hu x)
  exact congrArg (fun A : ℂ →L[ℝ] B × E => (A a).2) h

/-- Pullback of the ambient two-form pr₂*ω along (π,u). This equality
uses only the second factor, regardless of the rank of dπ. -/
theorem graph_pullback
    (hπ : MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,B) π)
    (hu : MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u)
    (ω : Y → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x : M) (a b : ℂ) :
    let du : ℂ →L[ℝ] B × E := mfderiv 𝓘(ℝ,ℂ) ((𝓘(ℝ,B)).prod 𝓘(ℝ,E)) (graph π u) x
    ω (u x) (du a).2 (du b).2 =
      ω (u x) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u x a) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u x b) := by
  exact congrArg₂ (fun p q => ω (u x) p q)
    (vertical_derivative π u hπ hu x a) (vertical_derivative π u hπ hu x b)

def D (x : M) : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u x

def coefficients (x : M) (a : ℂ) : Components E :=
  ⟨(2 : ℝ)⁻¹ • (D (E := E) u x a - Complex.I • D (E := E) u x (Complex.I • a)),
   (2 : ℝ)⁻¹ • (D (E := E) u x a + Complex.I • D (E := E) u x (Complex.I • a)), 0, 0⟩

theorem split (x : M) (a : ℂ) :
    (coefficients (E := E) u x a).p + (coefficients (E := E) u x a).q = D (E := E) u x a := by
  unfold coefficients
  dsimp
  module

theorem real_eq_complex (h : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) u)
    (hr : MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u) (x : M) (a : ℂ) :
    D (E := E) u x a = mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) u x a := by
  have hd := h x
  rw [mdifferentiableAt_iff] at hd
  replace hd := hd.2
  simp only [modelWithCornersSelf_coe, Set.range_id, differentiableWithinAt_univ] at hd
  unfold D
  rw [(hr x).mfderiv_abuse, (h x).mfderiv_abuse]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  exact congrArg (fun l : ℂ →L[ℝ] E => l a) (hd.hasFDerivAt.restrictScalars ℝ).fderiv

theorem higgs_iff_holomorphic (hr : MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u) :
    (∀ x a, (coefficients (E := E) u x a).IsHiggs) ↔ MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) u := by
  constructor
  · intro h x
    apply mdifferentiableAt_of_zero_antilinearChartDerivative (hr x).continuousAt
    · have hd := hr x
      rw [mdifferentiableAt_iff] at hd
      replace hd := hd.2
      simp only [modelWithCornersSelf_coe, Set.range_id, differentiableWithinAt_univ] at hd
      exact hd
    · intro _ a
      have ha := (h x a).1
      change (2 : ℝ)⁻¹ • (D (E := E) u x a + Complex.I • D (E := E) u x (Complex.I • a)) = 0 at ha
      replace ha := (smul_eq_zero.mp ha).resolve_left (by norm_num)
      unfold D at ha
      rw [(hr x).mfderiv_abuse] at ha
      simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ] at ha
      exact ha
  · intro h x a
    let L : ℂ →L[ℂ] E := mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) u x
    refine ⟨?_, rfl⟩
    change (2 : ℝ)⁻¹ • (D (E := E) u x a + Complex.I • D (E := E) u x (Complex.I • a)) = 0
    have he : ∀ v, D (E := E) u x v = L v := real_eq_complex u h hr x
    rw [he, he, map_smul, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

variable [IsManifold 𝓘(ℂ,ℂ) 1 M] [IsManifold 𝓘(ℂ,E) 1 Y] [PreconnectedSpace M]

theorem flat_iff_constant (hr : MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u) :
    (∀ x a, (coefficients (E := E) u x a).IsFlat) ↔ ∀ x y, u x = u y := by
  constructor
  · intro h
    have hol := (higgs_iff_holomorphic u hr).mp fun x a => ⟨(h x a).2,rfl⟩
    have hz (x : M) : mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) u x = 0 := by
      apply ContinuousLinearMap.ext
      intro a
      change (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) u x a : E) = 0
      refine (real_eq_complex u hol hr x a).symm.trans ?_
      exact (split (E := E) u x a).symm.trans ((congrArg₂ (· + ·) (h x a).1 (h x a).2).trans (add_zero _))
    exact (Schwarz.locallyConstant_of_zero hol hz).apply_eq_of_preconnectedSpace
  · intro h x a
    have he : u = fun _ => u x := funext fun y => h y x
    have hz : D (E := E) u x = 0 := by
      rw [he]
      exact mfderiv_const
    simp [coefficients, Components.IsFlat, hz]


/-- In a unitary basis of the curve, the pullback of a positive Hermitian
two-form on Y has a single diagonal coefficient. -/
def pulledArea (e : M → Module.Basis (Fin 1) ℂ ℂ) (ω : Y → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (x : M) : ℝ :=
  Bochner.contraction (e x) (Bochner.pull (ω (u x)) (D (E := E) u x))

omit [IsManifold 𝓘(ℂ,ℂ) 1 M] [IsManifold 𝓘(ℂ,E) 1 Y] [PreconnectedSpace M] in
theorem area_formula (hr : MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u)
    (h : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) u)
    (e : M → Module.Basis (Fin 1) ℂ ℂ) (ω : Y → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (x : M) :
    pulledArea u e ω x = ω (u x) (D (E := E) u x (e x 0))
        (Complex.I • D (E := E) u x (e x 0)) := by
  let L : ℂ →L[ℂ] E := mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) u x
  have H : ∀ a, D (E := E) u x a = L a := real_eq_complex u h hr x
  simp only [pulledArea, Bochner.contraction, Bochner.pull, Fin.sum_univ_one, H, map_smul]

variable [CompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- Example 5.28. The scalar density is computed in local unitary frames
and continuity is required only of their invariant contraction. -/
theorem example528 (hr : MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u)
    (hg : ∀ x a, (coefficients (E := E) u x a).IsHiggs)
    (e : M → Module.Basis (Fin 1) ℂ ℂ) (ω : Y → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hω : ∀ y v, v ≠ 0 → 0 < ω y v (Complex.I • v))
    (hc : Continuous (pulledArea u e ω)) :
    let deg := Bochner.degree μ e (fun x => Bochner.pull (ω (u x)) (D (E := E) u x))
    0 ≤ deg ∧ (deg = 0 ↔ ∀ x y, u x = u y) ∧
      (deg = 0 ↔ ∀ x a, (coefficients (E := E) u x a).IsFlat) := by
  have h := (higgs_iff_holomorphic u hr).mp hg
  have nonneg (x : M) : 0 ≤ pulledArea u e ω x := by
    rw [area_formula u hr h]
    by_cases hz : D (E := E) u x (e x 0) = 0
    · simp [hz]
    exact (hω _ _ hz).le
  have eq : Bochner.degree μ e (fun x => Bochner.pull (ω (u x)) (D (E := E) u x)) =
      ∫ x, pulledArea u e ω x ∂μ := by
    simp only [Bochner.degree, Nat.cast_one, div_one, pulledArea]
  dsimp only
  rw [eq, flat_iff_constant u hr, and_self]
  refine ⟨integral_nonneg nonneg, ?_⟩
  constructor
  · intro hz
    have hv := integral_vanish hc nonneg hz
    have hd (x : M) : mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) u x = 0 := by
      let L : ℂ →L[ℂ] E := mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,E) u x
      suffices L = 0 from this
      apply ContinuousLinearMap.coe_injective
      apply (e x).ext
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change L (e x 0) = 0
      refine (real_eq_complex u h hr x (e x 0)).symm.trans ?_
      by_contra hne
      have hp := hω (u x) _ hne
      rw [← area_formula u hr h e ω x, hv] at hp
      exact lt_irrefl _ hp
    exact (Schwarz.locallyConstant_of_zero h hd).apply_eq_of_preconnectedSpace
  · intro he
    have hf := (flat_iff_constant u hr).mpr he
    have hp (x : M) : pulledArea u e ω x = 0 := by
      rw [area_formula u hr h e ω x, ← split, (hf x _).1, (hf x _).2]
      simp [coefficients]
    simp [hp]

end NonlinearBKNMorphism.Subexamples.MultiSection
