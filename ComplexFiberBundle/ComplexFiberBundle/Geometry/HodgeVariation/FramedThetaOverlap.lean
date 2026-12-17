import ComplexFiberBundle.Geometry.HodgeVariation.FramedThetaAnalytic

noncomputable section
open Filter Topology NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.ComplexGeometry.AssociatedBundle
open NzLean.DifferentialGeometry.Lemma232
open NzLean.NonlinearHarmonicMetrics.Lemma54
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (transition)
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
open Common LocalDolbeault
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X G : Type} {S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    {D : Type} [TopologicalSpace D] {Δ : Type*} [SMul Δ D]

open ComplexConjugate

theorem theta_linear {d : ℕ} (A : ℂ →L[ℝ] Coord d) (c : ℂ) :
    coeff10 (A c) (A (Complex.I • c)) =
      c • coeff10 (A 1) (A (Complex.I • (1 : ℂ))) := by
  let D := A.comp Complex.conjCLE.toContinuousLinearMap
  have he (v : ℂ) :
      antiPart D (conj v) = coeff10 (A v) (A (Complex.I • v)) := by
    rw [antiPart_apply]
    change (2:ℂ)⁻¹ • (A (conj (conj v)) + Complex.I • A (conj (Complex.I • conj v))) = _
    simp only [smul_eq_mul, map_mul, Complex.conj_I, starRingEnd_self_apply, neg_mul,
      map_neg,smul_neg,coeff10,sub_eq_add_neg]
  rw [← he,← he, map_one, show conj c = conj c • (1 : ℂ) by rw [smul_eq_mul,mul_one],
    antiPart_smul, starRingEnd_self_apply]

theorem theta_change {d : ℕ} {A C : ℂ →L[ℝ] Coord d} {T : Coord d →L[ℂ] Coord d}
    {φ : ℂ → ℂ} {x : ℂ} (hφ : DifferentiableAt ℂ φ x)
    (he : ∀ v, A v = T (C (fderiv ℝ φ x v))) :
    coeff10 (A 1) (A (Complex.I • (1 : ℂ))) =
      T (deriv φ x • coeff10 (C 1) (C (Complex.I • (1 : ℂ)))) := by
  have hf (v : ℂ) : fderiv ℝ φ x v = fderiv ℂ φ x v := by rw [hφ.fderiv_restrictScalars ℝ]; rfl
  rw [he,he,hf,hf,map_smul,← theta_linear]
  simp only [coeff10,map_smul,map_sub]
  rfl

/-- The holomorphic adjoint Higgs forms obey the correct overlap law,
including the derivative of the change of curve coordinates. -/
theorem framed_theta_overlap (L : LieCharts G) (ss : SemisimpleGroup G)
    {f : X → S} (A : SmoothProjectiveCurves f)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g) (s : S) :
    let B := curveManifold A genus s
    let Y := L.manifold
    letI := B.charted
    letI := L.charts
    letI : InnerProductSpace ℝ B.model := inferInstanceAs (InnerProductSpace ℝ ℂ)
    letI : NormedSpace ℝ Y.model := inferInstanceAs (NormedSpace ℝ (Coord L.dim))
    ∀ {π : D → B.carrier} {M : Δ → G} {u : Field B Y D}, IsHiggsField B Y π M u →
      (∀ (γ : Δ) d, π (γ • d) = π d) →
      (∀ a b : D, π b = π a → ∃! γ : Δ, γ • a = b) →
      ∀ (p q : B.carrier) (x : B.model), x ∈ (chartAt B.model p).target →
        (chartAt B.model p).symm x ∈ (chartAt B.model q).source →
        ∀ τ σ, Siu.LiftGerm π p x τ → Siu.LiftGerm π q (transition p q x) σ →
          let β := fun z : ℂ => bar B Y (u p τ) z (1 : ℂ) 0
          let δ := fun z : ℂ => bar B Y (u q σ) z (1 : ℂ) 0
          ∀ g h : ℂ → G, (∀ᶠ z in 𝓝 x, L.BarFrameAt β g z) →
            (∀ᶠ z in 𝓝 (transition p q x), L.BarFrameAt δ h z) →
            ∃ γ : Δ, (∀ᶠ z in 𝓝 x, τ z = γ • σ (transition p q z)) ∧
              let φ : ℂ → ℂ := transition p q
              let t := fun z => (g z)⁻¹ * (M γ * h (φ z))
              let P := fun z : ℂ => localAd Y (g z)⁻¹ (theta B Y (u p τ) z (1 : ℂ) 0)
              let Q := fun z : ℂ => localAd Y (h z)⁻¹ (theta B Y (u q σ) z (1 : ℂ) 0)
              AnalyticAt ℂ (fun z => L.coord (t x) (t z)) x ∧
              AnalyticAt ℂ P x ∧ AnalyticAt ℂ Q (φ x) ∧
              P x = localAd Y (t x) (deriv φ x • Q (φ x)) := by
  intro B Y
  let := B.charted
  let := L.charts
  let : InnerProductSpace ℝ B.model := inferInstanceAs (InnerProductSpace ℝ ℂ)
  let : NormedSpace ℝ Y.model := inferInstanceAs (NormedSpace ℝ (Coord L.dim))
  let : IsScalarTower ℝ ℂ Y.model := inferInstanceAs (IsScalarTower ℝ ℂ (Coord L.dim))
  have := L.countable
  obtain ⟨i,hG,_⟩ := L.groupStart ss
  let := i
  intro π M u hu hπ hfree p q x hx hq τ σ hτ hσ β δ g h hg hh
  obtain ⟨γ,hγ,ha⟩ := flat_frame_overlap L A genus s hu hπ hfree p q x hx hq τ σ hτ hσ g h hg hh
  refine ⟨γ,hγ,ha,framed_theta_analytic L ss A genus s hu p x hx τ hτ g hg,
    framed_theta_analytic L ss A genus s hu q _
      ((chartAt B.model q).map_source hq) σ hσ h hh,?_⟩
  let φ : ℂ → ℂ := transition p q
  obtain ⟨a,ha',ht⟩ := hu.2 p q x hx hq τ σ hτ hσ
  have he : π (τ x) = π (σ (φ x)) := by rw [hγ.self_of_nhds]; exact hπ γ _
  have hsame := (hfree _ _ he).unique ha'.self_of_nhds.symm hγ.self_of_nhds.symm
  subst a
  have hφ : AnalyticAt ℂ φ x := transition_analytic A genus s p q x hx hq
  have eq : theta B Y (u p τ) x (1 : ℂ) 0 = localAd Y (M γ)
      (deriv φ x • theta B Y (u q σ) (φ x) (1 : ℂ) 0) := by
    unfold theta
    simp only [add_zero]
    exact theta_change hφ.differentiableAt ht
  dsimp only
  rw [eq,← map_smul,← localAd_mul Y hG,← localAd_mul Y hG]
  simp only [φ,mul_assoc,mul_inv_cancel,mul_one]

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
