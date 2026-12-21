import NonlinearBKNMorphism.Analysis.Vanishing.VectorAlpha

/-!
# The complex exterior integral in the linear BKN identity

The complex one-form α pulled back from ∂φ splits into the norm
differential and the Chern current. Taking its wedge with the Lee form
recovers the exterior degree by Stokes. All factors of the dimension
are kept, so no cancellation is required in dimension zero.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Filter Topology Complex Bochner ChernLu Coupling.Global MeasureTheory
open scoped Manifold ContDiff

variable {E W S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [TopologicalSpace S]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    [ChartedSpace E S] {n : ℕ} [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 S]
    (Ω : Subfibrations.TwoForm E S) (hΩ : Subfibrations.Hermitian (baseComplex E S) Ω)
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [CompactSpace S] [T2Space S]

local instance leeSmooth : IsManifold 𝓘(ℝ,E) ∞ S := Graphs.realBaseSmooth E S

local notation "N" => Module.finrank ℂ E
local notation "fr" => unitaryFrame Ω hΩ
local notation "λ₀" => Frame.leeForm Ω hΩ
local notation "vol" => wedgeVolume Ω hΩ

/-- Integral of η ∧ ΛdΩ ∧ Ω^(n−1), with the real Lee form on the right. -/
def leeIntegral (η : S → E → ℝ) : ℝ :=
  wedgeDegree Ω hΩ (fun p v w => η p v * λ₀ p w - η p w * λ₀ p v)

theorem leeIntegral_primitive {η : S → E →L[ℝ] ℝ} {β : Subfibrations.TwoForm E S}
    (h : PrimitiveOf η β) :
    (N : ℝ) * leeIntegral Ω hΩ (fun p v => η p v) = (N : ℝ) * twoDegree Ω hΩ β := by
  by_cases hn : 0 < N
  case neg => simp [Nat.eq_zero_of_not_pos hn]
  have he (p : S) :
      contraction (fr p) (fun v w => η p v * λ₀ p w - η p w * λ₀ p v) =
        -leePairing Ω hΩ η p := by
    rw [contraction,leePairing,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [degree_of_primitive Ω hΩ η h hn,leeIntegral,wedgeDegree_eq_degree hΩ hn,
    ← wedgeVolume_eq_metric hΩ,degree]
  simp_rw [he]
  rw [integral_div,integral_neg,mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]

omit [CompactSpace S] [T2Space S] in
private theorem zero_scaled :
    (N : ℝ) * twoDegree Ω hΩ (0 : Subfibrations.TwoForm E S) = 0 := by
  by_cases hn : 0 < N
  case neg => simp [Nat.eq_zero_of_not_pos hn]
  rw [twoDegree_eq_integral Ω hΩ hn]
  have hval (s : S) : contraction (fr s)
      (fun v w => val (0 : Subfibrations.TwoForm E S) s ![v,w]) = 0 :=
    Finset.sum_eq_zero fun _ _ => rfl
  simp only [hval,zero_div,integral_zero,mul_zero]

variable [FiniteDimensional ℂ W]
    (R : ∀ p : S, ChernFrame W V n (chartAt E p)) (u : ∀ s, V s)
    (hR : HolomorphicFrames R) (hu : SmoothSection R u)

/-- Complex exterior integral of α ∧ ΛdΩ ∧ Ω^(n−1). -/
def alphaIntegral : ℂ :=
  (leeIntegral Ω hΩ (fun p v => (alpha R u p v).re) : ℂ) +
  (leeIntegral Ω hΩ (fun p v => (alpha R u p v).im) : ℂ) * I

include hR hu in
theorem exterior_alpha :
    (N : ℂ) * (twoDegree Ω hΩ (pulledPotential R u) : ℂ) =
      -(N : ℂ) * I * alphaIntegral Ω hΩ R u := by
  have h₁ := leeIntegral_primitive Ω hΩ (gradient_primitive R u hR hu)
  rw [zero_scaled] at h₁
  have h₂ := leeIntegral_primitive Ω hΩ (section_primitive hR hu)
  rw [derivative_eq_pulled R u hR hu] at h₂
  have h₃ := congrArg Complex.ofReal h₁
  have h₄ := congrArg Complex.ofReal h₂
  push_cast at h₃ h₄
  simp_rw [alphaIntegral,alpha_re R u hu,alpha_im R u hu]
  rw [← h₄]
  linear_combination I * h₃ + ((N : ℂ) *
    (leeIntegral Ω hΩ (fun p v => sectionCurrent R u p v) : ℂ)) * I_sq

include hR hu in
theorem torsion_exterior :
    (∫ p, inner ℂ (gradedTorsion R u Ω hΩ p) ((R p).unitary u (chartAt E p p)) ∂vol) =
      ((N : ℂ) * I / 2) * alphaIntegral Ω hΩ R u := by
  rw [(section_bkn R u Ω hΩ hR hu).2]
  linear_combination -(1/2 : ℂ) * exterior_alpha Ω hΩ R u hR hu

include hR hu in
/-- Equivalence of the linear graded form and the specialization of
the nonlinear identity. The torsion integral is the only correction. -/
theorem energy_iff :
    (((∫ p, barSq R u Ω hΩ p ∂vol : ℝ) : ℂ) =
      ((∫ p, primeSq R u Ω hΩ p ∂vol : ℝ) : ℂ) +
      (1/2 : ℂ) * ((∫ p, curvaturePair R u Ω hΩ p ∂vol : ℝ) : ℂ) +
      (∫ p, inner ℂ (gradedTorsion R u Ω hΩ p) ((R p).unitary u (chartAt E p p)) ∂vol)) ↔
    (∫ p, primeSq R u Ω hΩ p ∂vol) - (∫ p, barSq R u Ω hΩ p ∂vol) =
      ((N : ℝ)/2) * twoDegree Ω hΩ (pulledPotential R u) -
        (1/2 : ℝ) * (∫ p, curvaturePair R u Ω hΩ p ∂vol) := by
  rw [(section_bkn R u Ω hΩ hR hu).2]
  constructor
  · intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith
  intro h
  have hc := congrArg Complex.ofReal h
  push_cast at hc
  linear_combination -hc

end NonlinearBKNMorphism.Vanishing.Vector
