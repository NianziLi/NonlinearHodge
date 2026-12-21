import NonlinearBKNMorphism.Geometry.Subfibrations.SheetCompleteness
import NonlinearBKNMorphism.Geometry.Subfibrations.HermitianRiemannian

/-!
# A complete Hermitian metric across the branch locus

This is the completeness step in Lemma 5.3. The comparison is made
directly between two-forms, before passing to lengths of paths. The
holomorphic differential is allowed to have a kernel of arbitrary rank.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff

namespace NonlinearBKNMorphism.Subfibrations.Hermitian

variable {E F M S : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T3Space M]
    [TopologicalSpace S] [ChartedSpace F S] [IsManifold 𝓘(ℝ,F) ∞ S] [T3Space S]
    {J : AlmostComplex E M} {K : AlmostComplex F S}
    {Ω : TwoForm E M} {Ψ : TwoForm F S}
    (h : Hermitian J Ω) (hJ : J.Continuous)
    (b : Hermitian K Ψ) (hK : K.Continuous)
    {p : M → S}

local notation "I₁" => 𝓘(ℝ,E)
local notation "I₂" => 𝓘(ℝ,F)

/-- On a disconnected manifold the length distance can be infinite
between different components. -/
abbrev eMetricSpace (h : Hermitian J Ω) (hJ : J.Continuous) : EMetricSpace M := by
  let _ : RiemannianBundle (fun x : M => TangentSpace I₁ x) :=
    ⟨(h.riemannianMetric hJ).toRiemannianMetric⟩
  exact EMetricSpace.ofRiemannianMetric I₁ M

def Complete (h : Hermitian J Ω) (hJ : J.Continuous) : Prop :=
  MetricComplete I₁ (h.riemannianMetric hJ)

theorem complete_iff [PreconnectedSpace M] :
    h.Complete hJ ↔ (letI := h.metricSpace hJ
                     CompleteSpace M) := Iff.rfl


variable (hp : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ p) (hol : PseudoHolomorphic J K p)
    (dom : ∀ z, diagonal J (pullTwo E p Ψ) z ≤ diagonal J Ω z)

omit [T3Space M] [T3Space S] in
include hol dom in
theorem inner_le (x : M) (v : TangentSpace I₁ x) :
    (b.riemannianMetric hK).inner (p x) (mfderiv I₁ I₂ p x v) (mfderiv I₁ I₂ p x v) ≤
      (h.riemannianMetric hJ).inner x v v := by
  rw [inner_diag, inner_diag]
  rw [diagonal_pull hol] at dom
  exact dom ⟨x,v⟩

include hp hol dom in
theorem lipschitz_of_pullback :
    letI := h.eMetricSpace hJ
    letI := b.eMetricSpace hK
    LipschitzWith 1 p := by
  let _ : RiemannianBundle (fun x : M => TangentSpace I₁ x) :=
    ⟨(h.riemannianMetric hJ).toRiemannianMetric⟩
  let _ : RiemannianBundle (fun s : S => TangentSpace I₂ s) :=
    ⟨(b.riemannianMetric hK).toRiemannianMetric⟩
  let _ := h.eMetricSpace hJ
  let _ := b.eMetricSpace hK
  have hd : DominatesPullback I₁ I₂ p := h.inner_le hJ b hK hol dom
  exact hd.lipschitz (hp.of_le (by simp))

include hp hol in
/-- Completeness across the ramification locus under the sheetwise
properness in Definition 5.1. The proof uses no covering property. -/
theorem complete_of_pullback (proper : ProperOnComponents p)
    (hdom : ∀ z, diagonal J (pullTwo E p Ψ) z ≤ diagonal J Ω z)
    (hs : b.Complete hK) : h.Complete hJ :=
  metricComplete_on_components (h.riemannianMetric hJ) (b.riemannianMetric hK)
    (hp.of_le (by simp)) proper (h.inner_le hJ b hK hol hdom) hs

include hp hol in
theorem complete_of_proper (proper : IsProperMap p)
    (hdom : ∀ z, diagonal J (pullTwo E p Ψ) z ≤ diagonal J Ω z)
    (hs : b.Complete hK) : h.Complete hJ :=
  metricComplete_of_proper (h.riemannianMetric hJ) (b.riemannianMetric hK)
    (hp.of_le (by simp)) proper (h.inner_le hJ b hK hol hdom) hs

include hp hol in
/-- Version for the ordinary path metrics of connected manifolds. -/
theorem completeSpace_of_pullback [PreconnectedSpace M] [PreconnectedSpace S]
    (proper : letI := h.metricSpace hJ
              letI := b.metricSpace hK
              LocallyProperOnSheets p)
    (hdom : ∀ z, diagonal J (pullTwo E p Ψ) z ≤ diagonal J Ω z)
    (hs : letI := b.metricSpace hK
          CompleteSpace S) :
    letI := h.metricSpace hJ
    letI := b.metricSpace hK
    LipschitzWith 1 p ∧ CompleteSpace M := by
  let _ := h.metricSpace hJ
  let _ := b.metricSpace hK
  exact ⟨h.lipschitz_of_pullback hJ b hK hp hol hdom,
    h.complete_of_pullback hJ b hK hp hol proper hdom hs⟩

end NonlinearBKNMorphism.Subfibrations.Hermitian
