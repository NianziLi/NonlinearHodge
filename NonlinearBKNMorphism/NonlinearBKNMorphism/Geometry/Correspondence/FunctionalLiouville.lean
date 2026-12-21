import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville
import NonlinearBKNMorphism.Geometry.Correspondence.CompactFamilyDerivative

/-! # Liouville's theorem after testing a compact family against a linear functional -/

noncomputable section

open Complex Set Metric

namespace NonlinearBKNMorphism.ProjectiveMonodromy

/-- A functional annihilating the antiholomorphic derivatives of a family
turns that family into an entire scalar function. -/
theorem functional_holomorphic {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    (F : ℂ → V) (hF : Differentiable ℝ F)
    (S : Submodule ℂ V) (hb : ∀ t,
      (2 : ℝ)⁻¹ • (fderiv ℝ F t 1 + I • fderiv ℝ F t I) ∈ S)
    (ℓ : V →L[ℂ] ℂ) (hℓ : ∀ b ∈ S, ℓ b = 0) :
    Differentiable ℂ (fun t => ℓ (F t)) := by
  intro t
  have d := (ℓ.restrictScalars ℝ).hasFDerivAt.comp t (hF t).hasFDerivAt
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨d.differentiableAt, ?_⟩
  have hzero : (2 : ℝ)⁻¹ • (ℓ (fderiv ℝ F t 1) + I • ℓ (fderiv ℝ F t I)) = 0 := by
    rw [← map_smul, ← map_add]
    change (2 : ℝ)⁻¹ • (ℓ.restrictScalars ℝ) (fderiv ℝ F t 1 + I • fderiv ℝ F t I) = 0
    rw [← map_smul]
    exact hℓ _ (hb t)
  have hcr := (smul_eq_zero.mp hzero).resolve_left (by norm_num)
  change fderiv ℝ ((ℓ.restrictScalars ℝ) ∘ F) t I =
    I • fderiv ℝ ((ℓ.restrictScalars ℝ) ∘ F) t 1
  rw [d.fderiv]
  change ℓ (fderiv ℝ F t I) = I • ℓ (fderiv ℝ F t 1)
  rw [eq_neg_of_add_eq_zero_left hcr, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]

variable {ι E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (K : ι → Set E) (g : ι → ℂ → E → A)
    (h : ∀ i t, ∀ x ∈ K i, ContDiffAt ℝ 1 (Function.uncurry (g i)) (t,x))

/-- A finite collection of families on compact sets, bundled into a product. -/
def compactVector (t : ℂ) : ∀ i, C(↥(K i),A) :=
  fun i => compactFamily (K i) (g i) (h i) t

@[simp] theorem compactVector_apply (t : ℂ) (i : ι) (x : K i) :
    compactVector K g h t i x = g i t x.val := rfl

variable [∀ i, CompactSpace (K i)]

theorem compactVector_differentiable : Differentiable ℝ (compactVector K g h) :=
  differentiable_pi.mpr fun i t => compactFamily_differentiableAt (K i) (g i) (h i) t

theorem compactVector_fderiv (t z : ℂ) (i : ι) (x : K i) :
    fderiv ℝ (compactVector K g h) t z i x = fderiv ℝ (fun s => g i s x.val) t z := by
  have hi := fderiv_apply (compactVector_differentiable K g h t) i
  rw [← compactFamily_fderiv (K i) (g i) (h i) t z x]
  exact congrArg (fun L : ℂ →L[ℝ] C(↥(K i),A) => L z x) hi.symm

variable [Fintype ι] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]

/-- If the antiholomorphic derivatives lie in a fixed subspace, a bounded
functional value along the family is constant whenever the functional
annihilates this subspace. No closedness of the subspace is required. -/
theorem functional_liouville
    (S : Submodule ℂ (∀ i, C(↥(K i),A)))
    (hb : ∀ t, ∃ b ∈ S, ∀ i (x : K i), b i x =
      (2 : ℝ)⁻¹ • (fderiv ℝ (fun s => g i s x.val) t 1 +
        I • fderiv ℝ (fun s => g i s x.val) t I))
    (ℓ : (∀ i, C(↥(K i),A)) →L[ℂ] ℂ)
    (hℓ : ∀ b ∈ S, ℓ b = 0)
    {C : ℝ} (hC : ∀ t, ‖ℓ (compactVector K g h t)‖ ≤ C) (t : ℂ) :
    ℓ (compactVector K g h t) = ℓ (compactVector K g h 0) := by
  have hbar (s : ℂ) : (2 : ℝ)⁻¹ • (fderiv ℝ (compactVector K g h) s 1 +
      I • fderiv ℝ (compactVector K g h) s I) ∈ S := by
    obtain ⟨b, hbS, he⟩ := hb s
    convert hbS using 1
    funext i
    apply ContinuousMap.ext
    intro x
    change (2 : ℝ)⁻¹ • (fderiv ℝ (compactVector K g h) s 1 i x +
      I • fderiv ℝ (compactVector K g h) s I i x) = b i x
    rw [compactVector_fderiv, compactVector_fderiv, he]
  have hol := functional_holomorphic (compactVector K g h)
    (compactVector_differentiable K g h) S hbar ℓ hℓ
  apply hol.apply_eq_apply_of_bounded _ t 0
  apply (isBounded_closedBall (x := (0 : ℂ)) (r := C)).subset
  rintro _ ⟨z, rfl⟩
  exact mem_closedBall_zero_iff.mpr (hC z)

end NonlinearBKNMorphism.ProjectiveMonodromy
