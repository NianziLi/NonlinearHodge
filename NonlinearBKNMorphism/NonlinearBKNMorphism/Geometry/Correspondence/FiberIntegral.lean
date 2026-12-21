import NonlinearBKNMorphism.Cohomology.Transgression.FiberEnergy
import NonlinearBKNMorphism.Geometry.Correspondence.Degree
import NonlinearBKNMorphism.Analysis.Integration.Stokes

/-!
# Elimination of the integrated obstruction by fiber integration

The argument uses a second frame, adapted to the fibration. It need not
be the one used to define the combined degree. The volume measures are
required to have full support on the base and separately on each fiber.
-/

noncomputable section
open MeasureTheory

namespace NonlinearBKNMorphism.Transgression

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {Y : Type*} [MeasurableSpace Y] {k : ℕ}

/-- Two normal variations for a commuting real coordinate pair. In the
harmonic case the two transported Hamiltonians have equal horizontal
derivatives. The resulting derivatives of their integrals need not agree. -/
structure VariationPair (k : ℕ) (ν : Measure Y) (c : Y → Components U) where
  m : Y → ℝ
  P : NormalVariation k (fun x => realA (c x)) (fun x => imagK (c x)) m
  Q : NormalVariation k (fun x => imagA (c x)) (fun x => realK (c x)) m
  hp : Controlled ν P.integrand
  hq : Controlled ν Q.integrand
  hu : Integrable (fun x => symp (realA (c x)) (imagK (c x))) ν
  hv : Integrable (fun x => symp (imagA (c x)) (realK (c x))) ν
  hm : Integrable m ν
  hc : Integrable (fun x => (c x).conjugateEnergy) ν
  hd : Integrable (fun x => (c x).energy) ν

namespace VariationPair
variable {ν : Measure Y} {c : Y → Components U} (P : VariationPair k ν c)

def derivative : ℝ := deriv (P.P.beta ν) 0 - deriv (P.Q.beta ν) 0

theorem difference :
    (∫ x, (c x).conjugateEnergy ∂ν) - (∫ x, (c x).energy ∂ν) = -2 * P.derivative := by
  simpa only [derivative, Pi.zero_apply, sub_self, sub_zero, integral_zero, mul_zero, add_zero] using
    transgression_dc_direction c P.P P.Q P.hp P.hq P.hu P.hv P.hm P.hm
      (integrable_zero Y ℝ ν) P.hc P.hd

end VariationPair

variable {S X : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {n : ℕ} {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℂ (E x)]

/-- The orthogonal representatives are expressed in pointwise unitary
coordinates. No continuous trivialization is used. -/
def inFrame (C : (x : X) → Fin n → Components (E x)) (e : (x : X) → E x ≃ₗᵢ[ℂ] U)
    (π : X → S) (s : S) (i : Fin n) (x : {x // π x = s}) : Components U :=
  let a := C x.val i
  ⟨e x.val a.p, e x.val a.q, e x.val a.t, e x.val a.b⟩

variable (C : (x : X) → Fin n → Components (E x)) (e : (x : X) → E x ≃ₗᵢ[ℂ] U)
    (π : X → S) (ν : (s : S) → Measure {x // π x = s})
    (P : ∀ s i, VariationPair k (ν s) (inFrame C e π s i))

def fiberConjugate (s : S) : ℝ :=
  ∑ i, ∫ x, (inFrame C e π s i x).conjugateEnergy ∂ν s

def fiberEnergy (s : S) : ℝ :=
  ∑ i, ∫ x, (inFrame C e π s i x).energy ∂ν s

def betaTrace (s : S) : ℝ := ∑ i, (P s i).derivative

omit [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [TopologicalSpace X] [OpensMeasurableSpace X] in
theorem fiber_difference (s : S) :
    fiberConjugate C e π ν s - fiberEnergy C e π ν s = -2 * betaTrace C e π ν P s := by
  unfold fiberConjugate fiberEnergy betaTrace
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (P s i).difference

variable [CompactSpace S] [∀ s, CompactSpace {x // π x = s}]
    [∀ s, IsFiniteMeasureOnCompacts (ν s)] [∀ s, (ν s).IsOpenPosMeasure]
    (μ : Measure S) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]

/-- Theorem 5.35 for the given variational and Stokes data. Two uses of
full support remove the two almost-everywhere qualifiers. -/
theorem flat_implies_higgs
    (hc : Continuous (fiberConjugate C e π ν))
    (hy : ∀ s i, Continuous (fun x => (inFrame C e π s i x).conjugateEnergy))
    (stokes : ∫ s, betaTrace C e π ν P s ∂μ = 0) (f : Frame.Flat C) :
    Frame.Higgs C := by
  have flat (s : S) (i : Fin n) (x : {x // π x = s}) : (inFrame C e π s i x).IsFlat :=
    ⟨congrArg (e x.val) (f x.val i).1, congrArg (e x.val) (f x.val i).2⟩
  have zero (s : S) : fiberEnergy C e π ν s = 0 := by
    simp only [fiberEnergy, fun i x => (inFrame C e π s i x).energy_zero_iff.mpr (flat s i x),
      integral_zero, Finset.sum_const_zero]
  have eq (s : S) : fiberConjugate C e π ν s = -2 * betaTrace C e π ν P s := by
    simpa only [zero, sub_zero] using fiber_difference C e π ν P s
  have hz : (∫ s, fiberConjugate C e π ν s ∂μ) = 0 := by
    simp only [eq, integral_const_mul, stokes, mul_zero]
  have nn (s : S) (i : Fin n) : 0 ≤ ∫ x, (inFrame C e π s i x).conjugateEnergy ∂ν s :=
    integral_nonneg fun x => (inFrame C e π s i x).conjugate_nonneg
  have fib := integral_vanish hc (fun s => Finset.sum_nonneg fun i _ => nn s i) hz
  have pt (s : S) (i : Fin n) (x : {x // π x = s}) : (inFrame C e π s i x).IsHiggs := by
    have h₀ := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn s i)).mp
      (show (∑ i, ∫ y, (inFrame C e π s i y).conjugateEnergy ∂ν s) = 0 from fib s) i
        (Finset.mem_univ _)
    have h := integral_vanish (hy s i) (fun y => (inFrame C e π s i y).conjugate_nonneg) h₀ x
    rw [(flat s i x).conjugate_eq] at h
    exact (inFrame C e π s i x).doublePrime_zero_iff.mp
      ((mul_eq_zero.mp h).resolve_left (by norm_num))
  intro x i
  have h := pt (π x) i ⟨x, rfl⟩
  exact ⟨(e x).injective (h.1.trans (map_zero (e x)).symm),
    (e x).injective (h.2.trans (map_zero (e x)).symm)⟩

end NonlinearBKNMorphism.Transgression
