import NonlinearBKNMorphism.Cohomology.Transgression.FiberEnergy

/-!
# The tangential forms and their contribution to the degree

For the two forms of Definition 5.20 the arguments occur in opposite
orders. Their diagonal entries use the same normalization h = −2iω.
The Hamiltonian argument is carried out one fiber and one unitary
direction at a time, before any integration over the base.
-/

noncomputable section
open MeasureTheory Filter Topology
open NonlinearBKNMorphism.Transgression

namespace NonlinearBKNMorphism.Subfibrations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : Submodule ℂ E) [F.HasOrthogonalProjection] {n : ℕ}

/-- Coefficient on two arguments. For the ∂̄ form, exchange a and b. -/
def omegaF (a b : E) : ℂ :=
  Complex.I / 2 * inner ℂ (F.starProjection b) (F.starProjection a)

theorem omega_diagonal (a : E) :
    omegaF F a a = Complex.I / 2 * ((‖F.starProjection a‖ : ℂ) ^ 2) := by
  rw [omegaF, inner_self_eq_norm_sq_to_K]
  rfl

/-- Lemma 5.21. The negative imaginary unit times the diagonal entry
is real and nonnegative, with strict positivity away from the kernel. -/
theorem omega_positive (a : E) :
    (-Complex.I * omegaF F a a).im = 0 ∧
    0 ≤ (-Complex.I * omegaF F a a).re ∧
    (0 < (-Complex.I * omegaF F a a).re ↔ F.starProjection a ≠ 0) := by
  rw [omega_diagonal, ← mul_assoc, ← mul_div_assoc, neg_mul, Complex.I_mul_I, neg_neg]
  simp
  rw [← Complex.ofReal_pow, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, sq_nonneg _, sq_pos_iff.trans norm_ne_zero_iff⟩

/-- Lemma 5.21. In a unitary frame the contraction is twice the sum
of the imaginary parts of the diagonal entries. -/
theorem omega_trace (a : Fin n → E) :
    (∑ i, 2 * (omegaF F (a i) (a i)).im) = ∑ i, ‖F.starProjection (a i)‖ ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [omega_diagonal, div_mul_eq_mul_div, Complex.div_ofNat_im, Complex.I_mul_im]
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  ring

/-- The tangential term is the difference in the order of Definition 5.22. -/
def tangentialDifference (v w : E) : ℝ :=
  ‖F.starProjection (v + Complex.I • w)‖ ^ 2 -
  ‖F.starProjection (-v + Complex.I • w)‖ ^ 2

theorem tangential_difference (v w : E) :
    tangentialDifference F v w =
      4 * (-symp (F.starProjection v) (F.starProjection w)) := by
  rw [tangentialDifference, map_add, map_add, map_neg, map_smul]
  linear_combination -higgs_pair (F.starProjection v) (F.starProjection w)

/-- Orthogonality removes the normal part of the Hamiltonian field
when its differential is tested on the submanifold. -/
theorem tangential_hamiltonian (v w : E) :
    symp v (F.starProjection w) = symp (F.starProjection v) (F.starProjection w) := by
  have h := (Submodule.mem_orthogonal' F _).mp
    (Submodule.sub_starProjection_mem_orthogonal (K := F) v) _ (F.starProjection_apply_mem w)
  rw [inner_sub_left, sub_eq_zero] at h
  exact congrArg Complex.im h

section Flow

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {G : Y → Submodule ℂ E} [∀ y, (G y).HasOrthogonalProjection] {v w : Y → E}

/-- The flow on a fiber, its realization in ambient symplectic charts,
and the ambient Hamiltonian potential. The path is the image of the
flow through y in a chart at y. Only a germ in time is needed. -/
structure TangentialFlow (ν : Measure Y) (G : Y → Submodule ℂ E)
    [∀ y, (G y).HasOrthogonalProjection] (v w : Y → E) where
  φ : ℝ → Y ≃ᵐ Y
  g : Y → ℝ
  path : Y → ℝ → E
  H : Y → E → ℝ
  pres : ∀ᶠ t in 𝓝 (0 : ℝ), MeasurePreserving (φ t) ν ν
  ctrl : Controlled ν (fun t y => g (φ t y))
  pull : ∀ y, ∀ᶠ t in 𝓝 (0 : ℝ), g (φ t y) = H y (path y t)
  speed : ∀ y, HasDerivAt (path y) ((G y).starProjection (w y)) 0
  differentiable : ∀ y, DifferentiableAt ℝ (H y) (path y 0)
  hamiltonian : ∀ y z, fderiv ℝ (H y) (path y 0) z = -symp (v y) z
  integrable : Integrable (fun y => -symp ((G y).starProjection (v y))
      ((G y).starProjection (w y))) ν

theorem TangentialFlow.poisson (P : TangentialFlow ν G v w) :
    (∫ y, -symp ((G y).starProjection (v y)) ((G y).starProjection (w y)) ∂ν) = 0 := by
  refine integral_of_flow_derivative P.φ P.g _ P.pres P.ctrl P.integrable.aestronglyMeasurable ?_
  intro y
  have h := (P.differentiable y).hasFDerivAt.comp_hasDerivAt 0 (P.speed y)
  rw [P.hamiltonian, tangential_hamiltonian] at h
  exact h.congr_of_eventuallyEq (P.pull y)

theorem TangentialFlow.fiber_zero (P : TangentialFlow ν G v w) :
    (∫ y, tangentialDifference (G y) (v y) (w y) ∂ν) = 0 := by
  simp_rw [tangential_difference]
  rw [integral_const_mul, P.poisson, mul_zero]

end Flow

omit [InnerProductSpace ℂ E] in
/-- A split form is positive on the direct sum of its vertical
and horizontal spaces, including the case of zero vertical dimension. -/
theorem split_metric_positive {B : Type*} [NormedAddCommGroup B]
    (x : E) (y : B) {l : ℝ} (hl : 0 < l) (h : (x,y) ≠ 0) :
    0 < ‖x‖ ^ 2 + l * ‖y‖ ^ 2 := by
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun he => h (by rw [hx, he]; rfl)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos hl (pow_pos (norm_pos_iff.mpr hy) _))
  exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hx) _)
    (mul_nonneg hl.le (sq_nonneg _))

section Split

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X] (π : X → S)
    (μ : Measure S) (σ : Measure X) (ν : (s : S) → Measure {x // π x = s})
    (G : X → Submodule ℂ E) [∀ x, (G x).HasOrthogonalProjection] (v w : Fin n → X → E)

/-- The split metric scales horizontal covector norms squared by l⁻¹. -/
def splitDensity (l : ℝ) (x : X) : ℝ :=
  l⁻¹ * ∑ i, tangentialDifference (G x) (v i x) (w i x)

/-- Lemma 5.23 for a split volume measure. The disintegration formula
is an input for all integrable functions and is independent of the
Higgs field. The base and fiber measures are the unnormalized powers. -/
theorem split_tangential_degree (k : ℕ) {l : ℝ} (_hl : 0 < l)
    (disintegrate : ∀ f : X → ℝ, Integrable f σ →
      (∫ x, f x ∂σ) = ((n+k).choose k : ℝ) * l ^ n *
        ∫ s, ∫ x, f x.val ∂ν s ∂μ)
    (h : Integrable (splitDensity G v w l) σ)
    (flow : ∀ s i, TangentialFlow (ν s) (fun x => G x.val)
      (fun x => v i x.val) (fun x => w i x.val)) :
    (n + k : ℝ)⁻¹ * (∫ x, splitDensity G v w l x ∂σ) = 0 := by
  have hf (s : S) : (∫ x, splitDensity G v w l x.val ∂ν s) = 0 := by
    have hi (i : Fin n) : Integrable (fun x : {x // π x = s} =>
        tangentialDifference (G x.val) (v i x.val) (w i x.val)) (ν s) := by
      simp_rw [tangential_difference]
      exact (flow s i).integrable.const_mul 4
    unfold splitDensity
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i),
      Finset.sum_eq_zero (fun i _ => (flow s i).fiber_zero), mul_zero]
  rw [disintegrate _ h]
  simp_rw [hf]
  simp

/-- At relative dimension zero the tangential contribution vanishes
for every metric, even at ramification points. -/
theorem tangential_degree_zero_dim (a b : Fin n → X → E) :
    (∫ x, ∑ i, (‖(⊥ : Submodule ℂ E).starProjection (a i x)‖^2 -
      ‖(⊥ : Submodule ℂ E).starProjection (b i x)‖^2) ∂σ) = 0 := by
  simp

end Split

end NonlinearBKNMorphism.Subfibrations
