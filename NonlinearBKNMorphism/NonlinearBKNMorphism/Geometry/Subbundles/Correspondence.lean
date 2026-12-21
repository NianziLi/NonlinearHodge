import NonlinearBKNMorphism.Geometry.Subbundles.Criteria
import NonlinearBKNMorphism.Geometry.Subbundles.Invariant
import NonlinearBKNMorphism.Analysis.Integration.Stokes

/-!
# Flat and Higgs subbundles in local frames

Here the invariance conditions are on actual local section germs.
Stokes is supplied by integration by parts on the localized coefficients
of the differential of the tangential Higgs trace wedged with ω^(n-1).
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles

open Matrix Complex MeasureTheory Measure
open scoped Matrix

variable {S U V : Type*} {n : ℕ} [Fintype U] [Fintype V]
    (c : S → Fin n → Slice U V)

/-- The two complex components of the flat connection act on sections of F. -/
def preservedByD : Prop :=
  ∀ x i, preservesSections (-I) ((c x i).A 0 + (c x i).θ 0) ∧
    preservesSections I (-((c x i).A 0)ᴴ + ((c x i).θ 0)ᴴ)

/-- The (0,1) operator preserves sections, and the Higgs tensor preserves
the subspace pointwise. -/
def preservedByHiggs : Prop :=
  ∀ x i, preservesSections I (-((c x i).A 0)ᴴ) ∧
    (∀ v, inFirst v → inFirst ((c x i).θ 0 *ᵥ v))

theorem preservedByD_iff : preservedByD c ↔ FlatSubbundle c :=
  forall_congr' fun x => forall_congr' fun i => (flat_sections (c x i)).symm

theorem preservedByHiggs_iff : preservedByHiggs c ↔ HiggsSubbundle c :=
  forall_congr' fun x => forall_congr' fun i => (higgs_sections (c x i)).symm

variable [MeasurableSpace S] [TopologicalSpace S] [CompactSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B]
    [BorelSpace B] [FiniteDimensional ℝ B] (ν : Measure B) [IsAddHaarMeasure ν]

/-- Lemma 4.24 with a finite chart decomposition of the differential
of the projected Higgs trace. -/
theorem flat_implies_higgs (hθ : ∀ x i, (c x i).HolomorphicField)
    (hc : Continuous (second c))
    (hloc : Bochner.LocalizedDifferential μ ν (fun x => ∑ i, (c x i).divergence))
    (hf : preservedByD c) : preservedByHiggs c := by
  exact (preservedByHiggs_iff c).mpr <| higgs_flat_subbundle_equiv2 c μ hθ hc
    (Bochner.localized_stokes μ ν hloc).2 ((preservedByD_iff c).mp hf)

/-- The two directions together, using the normalized curvature degree. -/
theorem flat_iff_higgs_degree_zero (hn : 0 < n)
    (hF : ∀ x i, (c x i).Hitchin) (hθ : ∀ x i, (c x i).HolomorphicField)
    (hp : Continuous (first c)) (hq : Continuous (second c))
    (hloc : Bochner.LocalizedDifferential μ ν (fun x => ∑ i, (c x i).divergence)) :
    preservedByD c ↔ preservedByHiggs c ∧ chernDegree c μ = 0 := by
  have crit : preservedByHiggs c → (preservedByD c ↔ chernDegree c μ = 0) :=
    fun hg => (preservedByD_iff c).trans <| higgs_flat_subbundle_equiv1 c μ hn hF hp
      ((preservedByHiggs_iff c).mp hg)
  constructor
  · intro hf
    have hg := flat_implies_higgs c μ ν hθ hq hloc hf
    exact ⟨hg, (crit hg).mp hf⟩
  · rintro ⟨hg, hd⟩
    exact (crit hg).mpr hd

end NonlinearBKNMorphism.Subbundles
