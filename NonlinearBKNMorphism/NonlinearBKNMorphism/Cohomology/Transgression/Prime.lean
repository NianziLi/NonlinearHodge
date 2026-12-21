import NonlinearBKNMorphism.Cohomology.Transgression.FiberEnergy
import NonlinearBKNMorphism.Cohomology.Transgression.Cohomology

/-!
# The two integrated normal energies and the transgressed degree

The first identity is summed in a unitary frame on the base, with the
volume of each fiber included in the base correction. The form on the
base is computed by its density in orthogonal lifts. Relating that density
to integration of exterior powers on the total space requires the
geometric pushforward formula.

One may choose the unitary frames separately at every point. In
particular, no triviality of the base or vertical tangent bundle is
required. Only the scalar sums need to be continuous.
-/

noncomputable section

open MeasureTheory Filter Topology

namespace NonlinearBKNMorphism.Transgression

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {n : ℕ} {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- The hypotheses for one real pair V, JV over one fiber.
The tangential projections of the two real infinitesimal actions are
Hamiltonian. Their volume-preserving flow is supplied in the coordinates
of the fiber, and the potential of the first is differentiated along
the flow of the second. -/
structure PrimeDirection (ν : Measure Y) (c : Y → Components E) where
  F : Y → Submodule ℂ E
  v : Y → E
  w : Y → E
  H : Y → ℝ
  R : Y → ℝ
  B : Y → ℝ
  ζ : ℝ
  theta : ∀ x, (c x).t = (F x)ᗮ.starProjection (v x + Complex.I • w x)
  conjugate : ∀ x, (c x).b = (F x)ᗮ.starProjection (-v x + Complex.I • w x)
  coupling : ∀ x, H x = -R x + ζ
  equivariance : ∀ x, B x = 4 * symp (v x) (w x)
  φ : ℝ → Y ≃ᵐ Y
  g : Y → ℝ
  pres : ∀ᶠ t in 𝓝 (0 : ℝ), MeasurePreserving (φ t) ν ν
  ctrl : Controlled ν (fun t x => g (φ t x))
  flow : ∀ x, HasDerivAt (fun t => g (φ t x))
      (-symp ((F x).starProjection (v x)) ((F x).starProjection (w x))) 0
  hT : Integrable (fun x => -symp ((F x).starProjection (v x)) ((F x).starProjection (w x))) ν
  hP : Integrable (fun x => (c x).prime) ν
  hQ : Integrable (fun x => (c x).doublePrime) ν
  hH : Integrable (fun x => symp (realA (c x)) (imagA (c x)) + H x) ν
  hζ : Integrable (fun _ : Y => ζ) ν
  hRB : Integrable (fun x => R x + B x) ν

def formTrace {c : Y → Fin n → Components E}
    (P : ∀ i, PrimeDirection ν (fun x => c x i)) : ℝ :=
  ∑ i, transgressedCoefficient ν (fun x => c x i) (P i).H (P i).ζ

def curvatureTrace {c : Y → Fin n → Components E}
    (P : ∀ i, PrimeDirection ν (fun x => c x i)) : ℝ :=
  ∑ i, ∫ x, (P i).R x + (P i).B x ∂ν

/-- Theorem 5.32, normal frame calculation over a fiber. It includes the
curvature term before the harmonic cancellation. -/
theorem transgression_prime {c : Y → Fin n → Components E}
    (P : ∀ i, PrimeDirection ν (fun x => c x i)) :
    (∫ x, Frame.prime c x ∂ν) - (∫ x, Frame.doublePrime c x ∂ν) =
      formTrace P + curvatureTrace P := by
  unfold Frame.prime Frame.doublePrime formTrace curvatureTrace
  rw [integral_finsetSum _ (fun i _ => (P i).hP),
      integral_finsetSum _ (fun i _ => (P i).hQ),
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let p := P i
  exact transgression_prime_direction _ p.F p.v p.w p.H p.R p.B p.ζ
    p.theta p.conjugate p.coupling p.equivariance p.φ p.g p.pres p.ctrl p.flow
    p.hT p.hP p.hQ p.hH p.hζ p.hRB

/-- The harmonic special case. The cancellation is pointwise along
the fiber and precedes integration. -/
theorem transgression_prime_harmonic {c : Y → Fin n → Components E}
    (P : ∀ i, PrimeDirection ν (fun x => c x i))
    (h : ∀ i x, (P i).R x + (P i).B x = 0) :
    (∫ x, Frame.prime c x ∂ν) - (∫ x, Frame.doublePrime c x ∂ν) =
      formTrace P := by
  rw [transgression_prime P]
  simp [curvatureTrace, h]

section Base

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [CompactSpace S] {μ : Measure S} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {X : S → Type*} [∀ s, MeasurableSpace (X s)]
    {vol : (s : S) → Measure (X s)}
    {C : (s : S) → X s → Fin n → Components E}

def transgressedDegree (μ : Measure S)
    (P : ∀ s i, PrimeDirection (vol s) (fun x => C s x i)) : ℝ :=
  ∫ s, formTrace (P s) / n ∂μ

omit [μ.IsOpenPosMeasure] in
theorem transgressed_integral (hn : 0 < n)
    (P : ∀ s i, PrimeDirection (vol s) (fun x => C s x i))
    (h : ∀ s i x, (P s i).R x + (P s i).B x = 0)
    (hp : Continuous (fun s => ∫ x, Frame.prime (C s) x ∂vol s))
    (hq : Continuous (fun s => ∫ x, Frame.doublePrime (C s) x ∂vol s)) :
    (∫ s, ∫ x, Frame.prime (C s) x ∂vol s ∂μ) -
        (∫ s, ∫ x, Frame.doublePrime (C s) x ∂vol s ∂μ) =
      (n : ℝ) * transgressedDegree μ P := by
  have ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [transgressedDegree, ← integral_sub (hp.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (hq.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  exact (transgression_prime_harmonic (P s) (h s)).trans (mul_div_cancel₀ _ ne).symm

variable [∀ s, TopologicalSpace (X s)] [∀ s, CompactSpace (X s)]
    [∀ s, OpensMeasurableSpace (X s)] [∀ s, IsFiniteMeasureOnCompacts (vol s)]
    [∀ s, (vol s).IsOpenPosMeasure]

/-- A zero transgressed degree detects flatness of a Higgs sub-fibration
by vanishing first on the base and then on each fiber. Both measures
must have full support. -/
theorem transgressed_degree_criterion (hn : 0 < n)
    (P : ∀ s i, PrimeDirection (vol s) (fun x => C s x i))
    (h : ∀ s i x, (P s i).R x + (P s i).B x = 0)
    (hp : Continuous (fun s => ∫ x, Frame.prime (C s) x ∂vol s))
    (hq : Continuous (fun s => ∫ x, Frame.doublePrime (C s) x ∂vol s))
    (hc : ∀ s, Continuous (Frame.prime (C s))) :
    ((∀ s, Frame.Flat (C s)) → transgressedDegree μ P = 0) ∧
    ((∀ s, Frame.Higgs (C s)) → 0 ≤ transgressedDegree μ P ∧
      ((∀ s, Frame.Flat (C s)) ↔ transgressedDegree μ P = 0)) := by
  have e := transgressed_integral (μ := μ) hn P h hp hq
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  have flat (hf : ∀ s, Frame.Flat (C s)) : transgressedDegree μ P = 0 := by
    have eq (s : S) : Frame.prime (C s) = Frame.doublePrime (C s) :=
      funext fun x => Finset.sum_congr rfl fun i _ => (hf s x i).eq_energies
    simp only [eq, sub_self] at e
    exact (mul_eq_zero.mp e.symm).resolve_left pos.ne'
  refine ⟨flat, fun hg => ?_⟩
  have hz (s : S) : Frame.doublePrime (C s) = 0 :=
    funext ((Frame.double_zero_iff (C s)).mpr (hg s))
  simp only [hz, Pi.zero_apply, integral_zero, sub_zero] at e
  have point (s : S) (x : X s) : 0 ≤ Frame.prime (C s) x :=
    Finset.sum_nonneg fun i _ => (C s x i).prime_nonneg
  have nn (s : S) : 0 ≤ ∫ x, Frame.prime (C s) x ∂vol s := integral_nonneg (point s)
  refine ⟨nonneg_of_mul_nonneg_right (e ▸ integral_nonneg nn) pos, flat, fun he s => ?_⟩
  rw [he, mul_zero] at e
  apply (Frame.flat_iff_of_higgs _ (hg s)).mpr
  exact integral_vanish (hc s) (point s) (integral_vanish hp nn e s)

end Base

end NonlinearBKNMorphism.Transgression
