import NonlinearBKNMorphism.Geometry.Correspondence.Primitives

/-!
# The two frames in the sub-fibration correspondence

In the degree formula one uses a unitary frame on the total space.
For the transgression one can use horizontal lifts of a base frame.
The two matrices below express changes of generators after passing to
the normal directions. They may be rectangular, since the vertical
directions can be omitted from the second frame.
-/

noncomputable section
namespace NonlinearBKNMorphism.Frame
open MeasureTheory Coupling Transgression

variable {X : Type*} {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] {n a : ℕ}
  {C : (x : X) → Fin n → Components (E x)} {A : (x : X) → Fin a → Components (E x)}

/-- Coordinate change on the normal components. The first and third
entries have type (1,0), the other two have type (0,1). -/
structure Expansion (C : (x : X) → Fin n → Components (E x))
    (A : (x : X) → Fin a → Components (E x)) where
  r : X → Fin a → Fin n → ℂ
  p : ∀ x i, (A x i).p = ∑ j, r x i j • (C x j).p
  t : ∀ x i, (A x i).t = ∑ j, r x i j • (C x j).t
  q : ∀ x i, (A x i).q = ∑ j, star (r x i j) • (C x j).q
  b : ∀ x i, (A x i).b = ∑ j, star (r x i j) • (C x j).b

theorem Expansion.flat (D : Expansion C A) (h : Flat C) : Flat A := by
  intro x i
  constructor
  · rw [D.p, D.t]
    exact Finset.sum_congr rfl fun j _ => congrArg (D.r x i j • ·) (h x j).1
  · rw [D.q, D.b]
    exact Finset.sum_congr rfl fun j _ => congrArg (star (D.r x i j) • ·) (h x j).2

theorem Expansion.higgs (D : Expansion C A) (h : Higgs C) : Higgs A := by
  intro x i
  constructor
  · simp [D.q, fun j => (h x j).1]
  · simp [D.t, fun j => (h x j).2]

variable {L T : X → Type*}
    [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    [∀ x, AddCommGroup (T x)] [∀ x, Module ℝ (T x)]
    (C : (x : X) → Fin n → Components (E x))
    (F : (x : X) → Submodule ℂ (E x)) [∀ x, (F x).HasOrthogonalProjection]
    (d : (x : X) → Fin n → Direction (E x) (L x))
    (R : (x : X) → Fin n → LiftPair (E x) (T x)) (ζ : X → Fin n → ℝ)
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {B S U : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [MeasurableSpace B] [BorelSpace B] [TopologicalSpace S] [MeasurableSpace S]
    [ChartedSpace B S] [CompactSpace S] [OpensMeasurableSpace S]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (π : X → S) [∀ s, CompactSpace {x // π x = s}] (σ : Measure S)
    [σ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts σ]
    (ν : (s : S) → Measure {x // π x = s})
    [∀ s, (ν s).IsOpenPosMeasure] [∀ s, IsFiniteMeasureOnCompacts (ν s)]
    (e : (x : X) → E x ≃ₗᵢ[ℂ] U) {k : ℕ}

/-- Theorem 1.11 in normal frames. The transgression uses a primitive
over the base. The combined degree is evaluated on the total space. -/
theorem subfibration_correspondence (hn : 0 < n) (h : Compatible C d) (m : Minimal d R ζ)
    (curv : ∀ x i, (d x i).curvature = 0)
    (hp : Continuous (prime (normal C F))) (hq : Continuous (doublePrime (normal C F)))
    (adapt : Expansion (normal C F) A) (back : Expansion A (normal C F))
    (P : ∀ s i, VariationPair k (ν s) (inFrame A e π s i))
    (hc : Continuous (fiberConjugate A e π ν))
    (hy : ∀ s i, Continuous (fun x => (inFrame A e π s i x).conjugateEnergy))
    (da : Measure B) [Measure.IsAddHaarMeasure da] {atlas : Bochner.VolumeAtlas σ da}
    {g : Bochner.Balanced atlas a} (β : Bochner.Primitive g) (hβ : RealizesBeta P β) :
    (Flat (normal C F) → combinedDegree C F R ζ μ = 0 ∧ Higgs (normal C F)) ∧
    (Higgs (normal C F) → 0 ≤ combinedDegree C F R ζ μ ∧
      (Flat (normal C F) ↔ combinedDegree C F R ζ μ = 0)) := by
  have hd := (compact_degree C F d R ζ μ hn h m curv hp hq).2
  have hz := (Bochner.localized_stokes σ da (beta_localized P β hβ)).2
  exact ⟨fun f => ⟨hd.1 f, back.higgs
    (flat_implies_higgs A e π ν P σ hc hy hz (adapt.flat f))⟩, hd.2⟩

/-- The finite multisection case, including ramification. With zero
relative tangent space, the anomaly vanishes before integration, so
no variation across a branch locus is used. -/
theorem multisection_correspondence [ChartedSpace B X]
    (hF : ∀ x, F x = ⊥) (hn : 0 < n) (h : Compatible C d) (m : Minimal d R ζ)
    (curv : ∀ x i, (d x i).curvature = 0)
    (hp : Continuous (prime (normal C F))) (hq : Continuous (doublePrime (normal C F)))
    (hc : Continuous (conjugate (normal C F))) (he : Continuous (energy (normal C F)))
    (hd : Continuous (divergence C d))
    (da : Measure B) [Measure.IsAddHaarMeasure da] {atlas : Bochner.VolumeAtlas μ da}
    {g : Bochner.Balanced atlas n} (α : Bochner.Primitive g) (hα : RealizesAlpha C d α) :
    (Flat (normal C F) → combinedDegree C F R ζ μ = 0 ∧ Higgs (normal C F)) ∧
    (Higgs (normal C F) → 0 ≤ combinedDegree C F R ζ μ ∧
      (Flat (normal C F) ↔ combinedDegree C F R ζ μ = 0)) := by
  have hdg := (compact_degree C F d R ζ μ hn h m curv hp hq).2
  have hz : anomaly C F = 0 := by
    funext x
    have hz' (y : E x) : (F x).starProjection y = 0 := by
      have hy := (F x).starProjection_apply_mem y
      have hb : (F x).starProjection y ∈ (⊥ : Submodule ℂ (E x)) := (le_of_eq (hF x)) hy
      simpa only [Submodule.mem_bot] using hb
    simp [anomaly, Components.proj, Components.pairing, hz']
  have ha : Continuous (anomaly C F) := hz.symm ▸ continuous_zero
  have hs := (Bochner.localized_stokes μ da (alpha_localized C d α hα)).2
  have hc' := (compact_anomaly C F d μ h hc he ha hd hs).2.2
  exact ⟨fun f => ⟨hdg.1 f, (hc' f).mpr (by simp [hz])⟩, hdg.2⟩

end NonlinearBKNMorphism.Frame
