import NonlinearBKNMorphism.Geometry.Mabuchi.LaplacianTestAverages
import NonlinearBKNMorphism.Geometry.Mabuchi.DistributionalHolomorphicDefect

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {n : ℕ}

/-- Real chart coefficients of i∂∂̄, with dᶜf = −df ∘ J / 2. -/
def ddcFlat (ψ : Coord n → ℝ) (z a b : Coord n) : ℝ :=
  let H := fderiv ℝ (fderiv ℝ ψ) z
  (H b (Complex.I • a) - H a (Complex.I • b)) / 2

lemma ddcFlat_smooth {ψ : Coord n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (a b : Coord n) :
    ContDiff ℝ ∞ (fun z => ddcFlat ψ z a b) := by
  have H₁ : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
  have H : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ ψ)) :=
    H₁.fderiv_right (by simp)
  have h (x y : Coord n) :
      ContDiff ℝ ∞ (fun z => fderiv ℝ (fderiv ℝ ψ) z x y) :=
    (H.clm_apply contDiff_const).clm_apply contDiff_const
  exact ((h b (Complex.I • a)).sub (h a (Complex.I • b))).div_const _

lemma ddcFlat_support (ψ : Coord n → ℝ) (a b : Coord n) :
    tsupport (fun z => ddcFlat ψ z a b) ⊆ tsupport ψ := by
  apply closure_minimal _ (isClosed_tsupport ψ)
  intro z hz
  by_contra hn
  have h : z ∉ tsupport (fderiv ℝ ψ) := fun h => hn (tsupport_fderiv_subset ℝ h)
  apply hz
  simp [ddcFlat, fderiv_of_notMem_tsupport ℝ h]

private lemma mixed_direction {f : Coord n → ℝ} {z : Coord n}
    (hf : ContDiffAt ℝ ∞ f z) (a b : Coord n) :
    direction a (direction b f) z = fderiv ℝ (fderiv ℝ f) z a b := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.fderiv_right (by simp)
  exact DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp z
    (hd.differentiableAt (by simp)).hasFDerivAt).fderiv) a

lemma realFrame_imaginary (j : Fin n) :
    realFrame n (j,true) = Complex.I • realFrame n (j,false) := by
  change complexify (Pi.basisFun ℝ (Fin n × Bool) (j,true)) =
    Complex.I • complexify (Pi.basisFun ℝ (Fin n × Bool) (j,false))
  funext i
  by_cases h : i = j
  · subst i
    simp [Pi.basisFun_apply, complexify]
  · simp [Pi.basisFun_apply, complexify, h]

/-- The trace over complex coordinate axes counts both real derivatives.
This also holds when the frame is empty. -/
theorem trace_ddcFlat {ψ : Coord n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z : Coord n) :
    2 * (∑ j : Fin n, ddcFlat ψ z (realFrame n (j,false))
      (Complex.I • realFrame n (j,false))) = flatLaplace ψ z := by
  rw [Finset.mul_sum, flatLaplace, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool, mixed_direction hψ.contDiffAt, mixed_direction hψ.contDiffAt,
    realFrame_imaginary]
  simp only [ddcFlat, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  ring

private lemma direction_support (ψ : Coord n → ℝ) (a : Coord n) :
    tsupport (direction a ψ) ⊆ tsupport ψ := by
  apply closure_minimal _ (isClosed_tsupport ψ)
  intro z hz
  by_contra hn
  apply hz
  simp [direction, fderiv_of_notMem_tsupport ℝ hn]

private lemma product_on_support {K : Set (Coord n)} (hk : IsCompact K)
    {ψ f : Coord n → ℝ} (hψ : Continuous ψ) (hs : tsupport ψ ⊆ K)
    (hf : ∀ z ∈ K, ContinuousAt f z) :
    Integrable (fun z => ψ z * f z) (chartLebesgue n) := by
  have hc : ContinuousOn f K := fun z hz => (hf z hz).continuousWithinAt
  exact ((hψ.continuousOn.mul hc).integrableOn_compact hk).integrable_of_forall_notMem_eq_zero
    (fun z hz => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (fun h => hz (hs h))) _)

private lemma first_ibp {ψ f : Coord n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (hf : ∀ z ∈ tsupport ψ, ContDiffAt ℝ ∞ f z) (v : Coord n) :
    Integrable (fun z => ψ z * direction v f z) (chartLebesgue n) ∧
    Integrable (fun z => direction v ψ z * f z) (chartLebesgue n) ∧
    (∫ z, ψ z * direction v f z ∂chartLebesgue n) =
      -(∫ z, direction v ψ z * f z ∂chartLebesgue n) := by
  have hc : ∀ z ∈ tsupport ψ, ContinuousAt f z := fun z hz => (hf z hz).continuousAt
  have hd : ∀ z ∈ tsupport ψ, ContinuousAt (direction v f) z := fun z hz =>
    ((hf z hz).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hi := product_on_support hk hψ.continuous (Set.Subset.refl _) hd
  have hi' := product_on_support hk (smooth_direction v hψ).continuous (direction_support ψ v) hc
  have hi₀ := product_on_support hk hψ.continuous (Set.Subset.refl _) hc
  exact ⟨hi,hi',integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi' hi hi₀
    (fun z _ => hψ.differentiable (by simp) z)
    (fun z hz => (hf z hz).differentiableAt (by simp))⟩

/-- Two integrations by parts move both derivatives to the test.
Only the germ of the potential on the support of the test is needed. -/
private lemma mixed_ibp {ψ f : Coord n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (hf : ∀ z ∈ tsupport ψ, ContDiffAt ℝ ∞ f z)
    (a b : Coord n) :
    Integrable (fun z => ψ z * fderiv ℝ (fderiv ℝ f) z a b) (chartLebesgue n) ∧
    Integrable (fun z => f z * fderiv ℝ (fderiv ℝ ψ) z a b) (chartLebesgue n) ∧
    (∫ z, ψ z * fderiv ℝ (fderiv ℝ f) z a b ∂chartLebesgue n) =
      ∫ z, f z * fderiv ℝ (fderiv ℝ ψ) z a b ∂chartLebesgue n := by
  have hdf (z) (hz : z ∈ tsupport ψ) : ContDiffAt ℝ ∞ (direction b f) z := by
    have h : ContDiffAt ℝ ∞ (fderiv ℝ f) z := (hf z hz).fderiv_right (by simp)
    exact h.clm_apply contDiffAt_const
  have hs := direction_support ψ a
  have hk' : HasCompactSupport (direction a ψ) :=
    IsCompact.of_isClosed_subset hk (isClosed_tsupport _) hs
  obtain ⟨hi,_,he⟩ := first_ibp hψ hk hdf a
  obtain ⟨_,hi',he'⟩ := first_ibp (smooth_direction a hψ) hk' (f := f)
    (fun z hz => hf z (hs hz)) b
  have h₁ : (fun z => ψ z * fderiv ℝ (fderiv ℝ f) z a b) =
      fun z => ψ z * direction a (direction b f) z := by
    funext z
    by_cases hz : z ∈ tsupport ψ
    · rw [mixed_direction (hf z hz)]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]
  have h₂ : (fun z => f z * fderiv ℝ (fderiv ℝ ψ) z a b) =
      fun z => direction b (direction a ψ) z * f z := by
    funext z
    rw [mixed_direction hψ.contDiffAt, hψ.contDiffAt.isSymmSndFDerivAt (by simp) b a, mul_comm]
  rw [h₁, h₂, he, he', neg_neg]
  exact ⟨hi,hi',rfl⟩

theorem ddcFlat_ibp {ψ f : Coord n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (hf : ∀ z ∈ tsupport ψ, ContDiffAt ℝ ∞ f z)
    (a b : Coord n) :
    Integrable (fun z => ψ z * ddcFlat f z a b) (chartLebesgue n) ∧
    Integrable (fun z => f z * ddcFlat ψ z a b) (chartLebesgue n) ∧
    (∫ z, ψ z * ddcFlat f z a b ∂chartLebesgue n) =
      ∫ z, f z * ddcFlat ψ z a b ∂chartLebesgue n := by
  obtain ⟨h₁,k₁,e₁⟩ := mixed_ibp hψ hk hf b (Complex.I • a)
  obtain ⟨h₂,k₂,e₂⟩ := mixed_ibp hψ hk hf a (Complex.I • b)
  simp only [ddcFlat, ← mul_div_assoc, mul_sub]
  refine ⟨(h₁.sub h₂).div_const _, (k₁.sub k₂).div_const _, ?_⟩
  rw [integral_div, integral_div, integral_sub h₁ h₂, integral_sub k₁ k₂, e₁, e₂]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

lemma ddc_integrable (u : HolomorphicVariation.Scalar n Y) (c : Patch n Y)
    {ψ : Coord n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ c.dom) (a b : Coord n) :
    Integrable (fun z => ψ z * ddc u.val c z a b) (chartLebesgue n) :=
  (ddcFlat_ibp hψ hk (fun z hz => u.property.2 c z (hs hz)) a b).1

/-- Smooth potentials in the weak approximation can be tested against
a chartwise second derivative without differentiating the limiting potential. -/
theorem ddc_ibp (u : HolomorphicVariation.Scalar n Y) (c : Patch n Y)
    {ψ : Coord n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ c.dom) (a b : Coord n) :
    (∫ z, ψ z * ddc u.val c z a b ∂chartLebesgue n) =
      ∫ z, (u.val ∘ c.param) z * ddcFlat ψ z a b ∂chartLebesgue n :=
  (ddcFlat_ibp hψ hk (fun z hz => u.property.2 c z (hs hz)) a b).2.2

end ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson
end
