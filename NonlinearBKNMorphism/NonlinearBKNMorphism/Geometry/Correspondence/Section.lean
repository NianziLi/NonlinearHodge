import NonlinearBKNMorphism.Geometry.Correspondence.Degree
import NonlinearBKNMorphism.Analysis.Integration.Stokes

/-!
# The degree-zero correspondence for sections

The tangential summand is zero. Both Kähler identities are applied
to the same coefficients, metric and volume form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Frame
open MeasureTheory Coupling

variable {S : Type*} {n : ℕ} {E L T : S → Type*}
    [∀ s, NormedAddCommGroup (E s)] [∀ s, InnerProductSpace ℂ (E s)]
    [∀ s, LieRing (L s)] [∀ s, LieAlgebra ℂ (L s)] [∀ s, Module ℝ (L s)]
    [∀ s, AddCommGroup (T s)] [∀ s, Module ℝ (T s)]
    (C : (s : S) → Fin n → Components (E s))
    (d : (s : S) → Fin n → Direction (E s) (L s))
    (R : (s : S) → Fin n → LiftPair (E s) (T s))
    (ζ : S → Fin n → ℝ)

@[simp] theorem normal_bot : normal C (fun _ => ⊥) = C := by
  funext s i
  have top (v : E s) : (⊤ : Submodule ℂ (E s)).starProjection v = v :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_top)
  simp [normal, Components.normal, Components.proj, top]

@[simp] theorem anomaly_bot : anomaly C (fun _ => ⊥) = 0 := by
  funext s
  simp [anomaly, Components.proj, Components.pairing]

variable [MeasurableSpace S] (μ : Measure S)

/-- Degree of u with the basic correction subtracted. -/
def sectionDegree : ℝ :=
  ∫ s, (∑ i, ((R s i).pull (C s i).p (C s i).q - ζ s i)) / n ∂μ

theorem combinedDegree_bot :
    combinedDegree C (fun _ => ⊥) R ζ μ = sectionDegree C R ζ μ := by
  simp [combinedDegree, sectionDegree, density, Components.correction]

variable [TopologicalSpace S] [CompactSpace S] [OpensMeasurableSpace S]
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasurableSpace A]
    [BorelSpace A] [FiniteDimensional ℝ A] (ν : Measure A) [Measure.IsAddHaarMeasure ν]

/-- Theorem 4.17, integrated implication. We use only the mixed
pseudocurvature condition and the localized Stokes representation. -/
theorem flat_section_is_higgs (h : Compatible C d)
    (hc : Continuous (conjugate C)) (he : Continuous (energy C))
    (hd : Continuous (divergence C d))
    (loc : Bochner.LocalizedDifferential μ ν (divergence C d)) (hf : Flat C) :
    Higgs C := by
  have a := compact_anomaly C (fun _ => ⊥) d μ h
    (by simpa only [normal_bot] using hc) (by simpa only [normal_bot] using he)
    (by rw [anomaly_bot]; exact continuous_const) hd (Bochner.localized_stokes μ ν loc).2
  rw [normal_bot, anomaly_bot] at a
  exact (a.2.2 hf).mpr (by simp)

/-- Corollary 4.19 with the minimal coupling, frame and Stokes data explicit. -/
theorem section_correspondence (hn : 0 < n) (h : Compatible C d) (m : Minimal d R ζ)
    (flat : ∀ s i, (d s i).curvature = 0)
    (hp : Continuous (prime C)) (hq : Continuous (doublePrime C))
    (hc : Continuous (conjugate C)) (he : Continuous (energy C))
    (hd : Continuous (divergence C d))
    (loc : Bochner.LocalizedDifferential μ ν (divergence C d)) :
    Flat C ↔ Higgs C ∧ sectionDegree C R ζ μ = 0 := by
  have a := compact_degree C (fun _ => ⊥) d R ζ μ hn h m flat
    (by simpa only [normal_bot] using hp) (by simpa only [normal_bot] using hq)
  rw [normal_bot, combinedDegree_bot] at a
  exact ⟨fun f => ⟨flat_section_is_higgs C d μ ν h hc he hd loc f, a.2.1 f⟩,
    fun ⟨g, z⟩ => (a.2.2 g).2.mpr z⟩

end NonlinearBKNMorphism.Frame
