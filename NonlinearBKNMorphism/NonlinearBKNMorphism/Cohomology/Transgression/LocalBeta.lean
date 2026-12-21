import NonlinearBKNMorphism.Cohomology.Transgression.Parallel

/-!
# Transgression on the base of a compact family

Theorem 5.35 in a coordinate atlas. Each chart has its own two transported
immersions, though the underlying one-form β is global. The pointwise
calculation supplies the divergence used below. In particular no
continuity of an integral as the fiber varies is needed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Transgression

open MeasureTheory Coupling Bochner Filter
open scoped Topology

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    {μ : Measure S} {da : Measure B} {n k : ℕ}
    {A : VolumeAtlas μ da} {g : Balanced A n}
    {V L E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [LieRing L] [LieAlgebra ℂ L] [Module ℝ L]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {Y : S → Type*} [∀ s, MeasurableSpace (Y s)] [∀ s, TopologicalSpace (Y s)]
    {ν : (s : S) → Measure (Y s)} {c : (s : S) → Fin n → Y s → Components E}

/-- Value of the pullback of β along each of the two coordinate lines.
These equalities precede differentiation. Only the values in the patch
containing the initial point are compared. -/
structure BetaCharts (V L : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [LieRing L] [LieAlgebra ℂ L] [Module ℝ L] (k : ℕ)
    (ν : (s : S) → Measure (Y s)) (c : (s : S) → Fin n → Y s → Components E)
    (β : Primitive g) where
  pair : ∀ i s, s ∈ (A.patch i).chart.source → ∀ r, ParallelPair V L k (c s r)
  first : ∀ i s hs r, (pair i s hs r).P.variation.beta (ν s) =ᶠ[𝓝 (0 : ℝ)]
    β.line i s (g.v i s r) (g.w i s r)
  second : ∀ i s hs r, (pair i s hs r).Q.variation.beta (ν s) =ᶠ[𝓝 (0 : ℝ)]
    β.line i s (g.w i s r) (g.v i s r)

def energyDifference (ν : (s : S) → Measure (Y s))
    (c : (s : S) → Fin n → Y s → Components E) (s : S) : ℝ :=
  ∑ r, ∫ y, (c s r y).conjugateEnergy - (c s r y).energy ∂ν s

namespace BetaCharts

variable {β : Primitive g} (T : BetaCharts V L k ν c β)

def Harmonic : Prop := ∀ i s hs r y,
  ((T.pair i s hs r).d y).Preserves ∧ ((T.pair i s hs r).d y).pseudoDouble = 0

variable [∀ s, OpensMeasurableSpace (Y s)] [∀ s, CompactSpace (Y s)]
    [∀ s, IsFiniteMeasureOnCompacts (ν s)]

/-- The full mixed-curvature term in 5.35, prior to harmonic specialization. -/
theorem trace_curvature (i : Fin A.count) (s : S) (hs : s ∈ (A.patch i).chart.source) :
    energyDifference ν c s = -2 * β.trace i s +
      2 * ∑ r, ∫ y, let d := (T.pair i s hs r).d y; d.μ (diag (d.pseudoPrime - d.pseudoDouble)) ∂ν s := by
  unfold energyDifference Primitive.trace
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [(T.pair i s hs r).curvature_identity (ν s), ParallelPair.derivative,
    ((β.line_derivative i s hs _ _).congr_of_eventuallyEq (T.first i s hs r)).deriv,
    ((β.line_derivative i s hs _ _).congr_of_eventuallyEq (T.second i s hs r)).deriv]

theorem divergence (h : T.Harmonic) :
    A.HasDivergence β.V (fun s => -(energyDifference ν c s) / 2) := by
  refine ⟨β.regular, fun i s hs => ?_⟩
  have hz (r : Fin n) (y : Y s) :
      let d := (T.pair i s hs r).d y
      d.μ (diag (d.pseudoPrime - d.pseudoDouble)) = 0 := by
    dsimp
    rw [← comoment_difference, parallel_of_harmonic _ (h i s hs r y).1
      (h i s hs r y).2, sub_self]
  rw [T.trace_curvature i s hs, β.div_eq i s hs]
  simp only [hz, integral_zero, Finset.sum_const_zero]
  ring

variable [OpensMeasurableSpace S] [BorelSpace B] [FiniteDimensional ℝ B]
    [Measure.IsAddHaarMeasure da] [∀ s, (ν s).IsOpenPosMeasure]

/-- The compact implication of Theorem 5.35. Only regularity of moving
densities and potentials on each individual fiber enters the proof. -/
theorem flat_to_higgs (h : T.Harmonic) (hf : ∀ s r y, (c s r y).IsFlat) :
    ∀ s r y, (c s r y).IsHiggs := by
  let f (s : S) (r : Fin n) (y : Y s) := (c s r y).conjugateEnergy - (c s r y).energy
  have pos (s r y) : 0 ≤ f s r y := by
    unfold f
    rw [(c s r y).energy_zero_iff.mpr (hf s r y), sub_zero]
    exact (c s r y).conjugate_nonneg
  have nn (s r) : 0 ≤ ∫ y, f s r y ∂ν s := integral_nonneg (pos s r)
  have hz := (T.divergence h).vanish (fun s =>
    div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Finset.sum_nonneg (fun r _ => nn s r))) (by norm_num))
  intro s r y
  have hs : (∑ j, ∫ z, f s j z ∂ν s) = 0 := by
    have eq := hz s
    change -(∑ j, ∫ z, f s j z ∂ν s) / 2 = 0 at eq
    linarith
  have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn s j)).mp hs r (Finset.mem_univ _)
  obtain ⟨i, hi⟩ := A.covers s
  have hy := integral_vanish (T.pair i s hi r).difference_continuous (pos s r) hr y
  rw [(c s r y).energy_zero_iff.mpr (hf s r y), sub_zero,
    (hf s r y).conjugate_eq] at hy
  exact (c s r y).doublePrime_zero_iff.mp ((mul_eq_zero.mp hy).resolve_left (by norm_num))

end BetaCharts

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {M : X → Type*} [∀ x, NormedAddCommGroup (M x)] [∀ x, InnerProductSpace ℂ (M x)]
    {C : (x : X) → Fin n → Components (M x)} {e : (x : X) → M x ≃ₗᵢ[ℂ] E}
    {π : X → S} {σ : (s : S) → Measure {x // π x = s}}
    [∀ s, CompactSpace {x // π x = s}] [∀ s, IsFiniteMeasureOnCompacts (σ s)]
    [∀ s, (σ s).IsOpenPosMeasure] [OpensMeasurableSpace S] [BorelSpace B]
    [FiniteDimensional ℝ B] [Measure.IsAddHaarMeasure da]

theorem flat_implies_higgs_in_charts {β : Primitive g}
    (T : BetaCharts V L k σ (inFrame C e π) β) (h : T.Harmonic) (f : Frame.Flat C) :
    Frame.Higgs C := by
  have flat (s : S) (i : Fin n) (x : {x // π x = s}) : (inFrame C e π s i x).IsFlat :=
    ⟨congrArg (e x.val) (f x.val i).1, congrArg (e x.val) (f x.val i).2⟩
  intro x i
  have hh := T.flat_to_higgs h flat (π x) i ⟨x, rfl⟩
  exact ⟨(e x).injective (hh.1.trans (map_zero (e x)).symm),
    (e x).injective (hh.2.trans (map_zero (e x)).symm)⟩

end NonlinearBKNMorphism.Transgression
