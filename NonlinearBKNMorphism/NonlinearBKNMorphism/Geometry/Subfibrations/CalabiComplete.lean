import NonlinearBKNMorphism.Geometry.Subfibrations.HermitianCompleteness

/-!
# Completeness from a proper base and radius map

A lower bound by the pulled back metric plus the square of the differential
of a real function makes both components of the map distance decreasing.
The two limits of a Cauchy sequence then give a compact set containing the
sequence, without any assumption on the connectedness of the manifolds.
-/

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.Subfibrations.Calabi
open Hermitian

variable {E F M S : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T3Space M]
    [TopologicalSpace S] [ChartedSpace F S] [IsManifold 𝓘(ℝ,F) ∞ S] [T3Space S]
    {J : AlmostComplex E M} {K : AlmostComplex F S}
    {Ω : TwoForm E M} {Ψ : TwoForm F S}

local notation "I₁" => 𝓘(ℝ,E)
local notation "I₂" => 𝓘(ℝ,F)

theorem complete_of_radius (h : Hermitian J Ω) (hJ : J.Continuous)
    (b : Hermitian K Ψ) (hK : K.Continuous) {p : M → S}
    (hp : ContMDiff I₁ I₂ ∞ p) (hol : PseudoHolomorphic J K p)
    {f : M → ℝ} (hf : ContMDiff I₁ 𝓘(ℝ,ℝ) ∞ f)
    (proper : IsProperMap (fun x => (p x, f x)))
    (hdom : ∀ z, diagonal J (pullTwo E p Ψ) z +
      (show ℝ from mfderiv I₁ 𝓘(ℝ,ℝ) f z.1 z.2) ^ 2 ≤ diagonal J Ω z)
    (hs : b.Complete hK) : h.Complete hJ := by
  let _ : RiemannianBundle (fun x : M => TangentSpace I₁ x) :=
    ⟨(h.riemannianMetric hJ).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun s : S => TangentSpace I₂ s) :=
    ⟨(b.riemannianMetric hK).toRiemannianMetric⟩
  let _ := h.eMetricSpace hJ
  let _ := b.eMetricSpace hK
  let _ : CompleteSpace S := hs
  have hproj : LipschitzWith 1 p :=
    h.lipschitz_of_pullback hJ b hK hp hol
      (fun z => (le_add_of_nonneg_right (sq_nonneg _)).trans (hdom z))
  have hdiff : DominatesPullback I₁ 𝓘(ℝ,ℝ) f := by
    intro x v
    let a : ℝ := mfderiv I₁ 𝓘(ℝ,ℝ) f x v
    change inner ℝ a a ≤ (h.riemannianMetric hJ).inner x v v
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, inner_diag]
    refine (le_add_of_nonneg_left ?_).trans (hdom ⟨x,v⟩)
    rw [diagonal_pull hol]
    change 0 ≤ diagonal K Ψ ⟨p x, mfderiv I₁ I₂ p x v⟩
    rw [← b.inner_diag hK]
    change 0 ≤ inner ℝ (mfderiv I₁ I₂ p x v) (mfderiv I₁ I₂ p x v)
    exact real_inner_self_nonneg
  have hrad : LipschitzWith 1 f := hdiff.lipschitz (hf.of_le (by simp))
  change CompleteSpace M
  apply EMetric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨s,hs⟩ := cauchySeq_tendsto_of_complete
    (hproj.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨r,hr⟩ := cauchySeq_tendsto_of_complete
    (hrad.uniformContinuous.comp_cauchySeq hu)
  have ht : Tendsto ((fun x => (p x, f x)) ∘ u) atTop (𝓝 (s,r)) :=
    hs.prodMk_nhds hr
  have hk := proper.isCompact_preimage ht.isCompact_insert_range
  have he : ∀ᶠ n in atTop,
      u n ∈ (fun x => (p x, f x)) ⁻¹' insert (s,r) (range ((fun x => (p x, f x)) ∘ u)) :=
    Eventually.of_forall fun n => Or.inr ⟨n,rfl⟩
  obtain ⟨x,-,hx⟩ := hk.isComplete (map u atTop) hu (le_principal_iff.mpr he)
  exact ⟨x,hx⟩

end NonlinearBKNMorphism.Subfibrations.Calabi

