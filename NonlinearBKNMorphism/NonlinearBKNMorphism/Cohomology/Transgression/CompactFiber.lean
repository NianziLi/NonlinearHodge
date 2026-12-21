import NonlinearBKNMorphism.Cohomology.Transgression.Regularity
import NonlinearBKNMorphism.Cohomology.Transgression.Prime

/-!
# Variations over compact fibers

Use time regularity and compactness to discharge all domination and
integrability conditions of the two variational arguments in §5.4.
-/

noncomputable section
open MeasureTheory Topology Filter
namespace NonlinearBKNMorphism.Transgression

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {k : ℕ}
  {c : X → Components E} {m : X → ℝ}
  (P : NormalVariation k (fun x => realA (c x)) (fun x => imagK (c x)) m)
  (Q : NormalVariation k (fun x => imagA (c x)) (fun x => realK (c x)) m)
  (ν : Measure X) [IsFiniteMeasureOnCompacts ν]

omit [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X] in
theorem conjugate_continuous (hp : P.Regular) (hq : Q.Regular)
    (hd : Continuous (fun x => (c x).energy)) :
    Continuous (fun x => (c x).conjugateEnergy) := by
  have h (x : X) : (c x).conjugateEnergy =
      -2 * (symp (realA (c x)) (imagK (c x)) - symp (imagA (c x)) (realK (c x))) +
      (c x).energy := sub_eq_iff_eq_add.mp (normal_cross _)
  simp_rw [h]
  exact (continuous_const.mul (hp.mixed.sub hq.mixed)).add hd

def VariationPair.ofRegular (hp : P.Regular) (hq : Q.Regular)
    (hd : Continuous (fun x => (c x).energy)) : VariationPair k ν c where
  m := m
  P := P
  Q := Q
  hp := hp.integrand.controlled ν
  hq := hq.integrand.controlled ν
  hu := hp.mixed.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  hv := hq.mixed.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  hm := hp.horizontal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  hc := (conjugate_continuous P Q hp hq hd).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  hd := hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The commuting-coordinate case of Theorem 5.35 on one real pair.
The moving comoment integrals and their derivatives are the original
functions. No domination or integrability assumption remains. -/
theorem transgression_dc_regular (hp : P.Regular) (hq : Q.Regular)
    (hd : Continuous (fun x => (c x).energy)) :
    (∫ x, (c x).conjugateEnergy ∂ν) - (∫ x, (c x).energy ∂ν) =
      -2 * (deriv (P.beta ν) 0 - deriv (Q.beta ν) 0) :=
  (VariationPair.ofRegular P Q ν hp hq hd).difference

/-- The input to the compact flat-to-Higgs implication. In particular
we do not impose continuity of the pointwise energy of a flat map. -/
structure RegularPair (k : ℕ) (c : X → Components E) where
  m : X → ℝ
  P : NormalVariation k (fun x => realA (c x)) (fun x => imagK (c x)) m
  Q : NormalVariation k (fun x => imagA (c x)) (fun x => realK (c x)) m
  hp : P.Regular
  hq : Q.Regular

namespace RegularPair

variable (R : RegularPair k c)

omit [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X] [InnerProductSpace ℂ E] in
theorem energy (hf : ∀ x, (c x).IsFlat) :
    Continuous (fun x => (c x).energy) := by
  simp only [fun x => (c x).energy_zero_iff.mpr (hf x)]
  exact continuous_const

def toVariationPair (hf : ∀ x, (c x).IsFlat) : VariationPair k ν c :=
  VariationPair.ofRegular R.P R.Q ν R.hp R.hq (energy hf)

omit [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X] in
include R in
theorem conjugate (hf : ∀ x, (c x).IsFlat) :
    Continuous (fun x => (c x).conjugateEnergy) :=
  conjugate_continuous R.P R.Q R.hp R.hq (energy hf)

end RegularPair

end NonlinearBKNMorphism.Transgression

namespace NonlinearBKNMorphism.Subfibrations

open NonlinearBKNMorphism.Transgression
variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ν : Measure X} [IsFiniteMeasureOnCompacts ν]
    {F : X → Submodule ℂ E} [∀ x, (F x).HasOrthogonalProjection] {v w : X → E}

/-- A volume-preserving flow on the fiber with its pulled-back
Hamiltonian. Continuous time differentiation of this pullback is
the only regularity input beyond the pointwise geometric data. -/
structure RegularFlow (ν : Measure X) (F : X → Submodule ℂ E)
    [∀ x, (F x).HasOrthogonalProjection] (v w : X → E) where
  φ : ℝ → X ≃ᵐ X
  g : X → ℝ
  path : X → ℝ → E
  H : X → E → ℝ
  pres : ∀ᶠ t in 𝓝 (0 : ℝ), MeasurePreserving (φ t) ν ν
  regular : TimeC1 (fun t x => g (φ t x))
  pull : ∀ x, ∀ᶠ t in 𝓝 (0 : ℝ), g (φ t x) = H x (path x t)
  speed : ∀ x, HasDerivAt (path x) ((F x).starProjection (w x)) 0
  differentiable : ∀ x, DifferentiableAt ℝ (H x) (path x 0)
  hamiltonian : ∀ x z, fderiv ℝ (H x) (path x 0) z = -symp (v x) z

def RegularFlow.toTangentialFlow (P : RegularFlow ν F v w) :
    TangentialFlow ν F v w where
  φ := P.φ
  g := P.g
  path := P.path
  H := P.H
  pres := P.pres
  ctrl := P.regular.controlled ν
  pull := P.pull
  speed := P.speed
  differentiable := P.differentiable
  hamiltonian := P.hamiltonian
  integrable := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    apply P.regular.derivative_zero
    intro x
    have h := (P.differentiable x).hasFDerivAt.comp_hasDerivAt 0 (P.speed x)
    rw [P.hamiltonian, tangential_hamiltonian] at h
    exact h.congr_of_eventuallyEq (P.pull x)

theorem RegularFlow.fiber_zero (P : RegularFlow ν F v w) :
    (∫ x, tangentialDifference (F x) (v x) (w x) ∂ν) = 0 :=
  P.toTangentialFlow.fiber_zero


omit [OpensMeasurableSpace X] [CompactSpace X] [IsFiniteMeasureOnCompacts ν] in
theorem RegularFlow.derivative (P : RegularFlow ν F v w) (x : X) :
    HasDerivAt (fun t => P.g (P.φ t x))
      (-symp ((F x).starProjection (v x)) ((F x).starProjection (w x))) 0 := by
  have h := (P.differentiable x).hasFDerivAt.comp_hasDerivAt 0 (P.speed x)
  rw [P.hamiltonian, tangential_hamiltonian] at h
  exact h.congr_of_eventuallyEq (P.pull x)

section Total

variable {S : Type*} [MeasurableSpace S] {n : ℕ} (π : X → S)
    (μ : Measure S) (σ : Measure X) [IsFiniteMeasureOnCompacts σ]
    (vol : (s : S) → Measure {x // π x = s})
    [∀ s, CompactSpace {x // π x = s}] [∀ s, IsFiniteMeasureOnCompacts (vol s)]
    (G : X → Submodule ℂ E) [∀ x, (G x).HasOrthogonalProjection]
    (a b : Fin n → X → E)

/-- The split metric calculation, with all fiber and total-space
integrability supplied by compactness and scalar regularity. -/
theorem split_tangential_degree_regular (k : ℕ) {l : ℝ} (hl : 0 < l)
    (disintegrate : ∀ f : X → ℝ, Integrable f σ →
      (∫ x, f x ∂σ) = ((n+k).choose k : ℝ) * l ^ n *
        ∫ s, ∫ x, f x.val ∂vol s ∂μ)
    (h : Continuous (splitDensity G a b l))
    (flow : ∀ s i, RegularFlow (vol s) (fun x => G x.val)
      (fun x => a i x.val) (fun x => b i x.val)) :
    (n + k : ℝ)⁻¹ * (∫ x, splitDensity G a b l x ∂σ) = 0 :=
  split_tangential_degree π μ σ vol G a b k hl disintegrate
    (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun s i => (flow s i).toTangentialFlow)

end Total

end NonlinearBKNMorphism.Subfibrations

namespace NonlinearBKNMorphism.Transgression

open NonlinearBKNMorphism.Subfibrations
variable {Y E : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [CompactSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]
    {c : Y → Components E} {n : ℕ}

/-- Geometric data of one pair of base directions, together with the
continuous energies and the Hamiltonian flow of the projected field.
No integral or integral identity is required. -/
structure RegularDirection (ν : Measure Y) (c : Y → Components E) where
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
  flow : RegularFlow ν F v w
  prime : Continuous (fun x => (c x).prime)
  doublePrime : Continuous (fun x => (c x).doublePrime)

namespace RegularDirection

variable (D : RegularDirection ν c)

omit [OpensMeasurableSpace Y] [CompactSpace Y] [IsFiniteMeasureOnCompacts ν] in
theorem form_continuous (h : Continuous (fun x => D.R x + D.B x)) :
    Continuous (fun x => symp (realA (c x)) (imagA (c x)) + D.H x) := by
  have e (x : Y) : symp (realA (c x)) (imagA (c x)) + D.H x =
      (c x).prime - (c x).doublePrime + D.ζ - (D.R x + D.B x) -
        4 * (-symp ((D.F x).starProjection (D.v x)) ((D.F x).starProjection (D.w x))) := by
    rw [normal_wirtinger, D.coupling, D.equivariance, Components.prime, Components.doublePrime,
      D.theta, D.conjugate]
    linear_combination -normal_higgs_pair (D.F x) (D.v x) (D.w x)
  simp_rw [e]
  exact (((D.prime.sub D.doublePrime).add continuous_const).sub h).sub
    (continuous_const.mul (D.flow.regular.derivative_zero D.flow.derivative))

def toPrimeDirection (h : Continuous (fun x => D.R x + D.B x)) : PrimeDirection ν c where
  F := D.F
  v := D.v
  w := D.w
  H := D.H
  R := D.R
  B := D.B
  ζ := D.ζ
  theta := D.theta
  conjugate := D.conjugate
  coupling := D.coupling
  equivariance := D.equivariance
  φ := D.flow.φ
  g := D.flow.g
  pres := D.flow.pres
  ctrl := D.flow.regular.controlled ν
  flow := D.flow.derivative
  hT := D.flow.toTangentialFlow.integrable
  hP := D.prime.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  hQ := D.doublePrime.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  hH := (D.form_continuous h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  hζ := integrable_const _
  hRB := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def harmonic (h : ∀ x, D.R x + D.B x = 0) : PrimeDirection ν c :=
  D.toPrimeDirection (by simp only [h]; exact continuous_const)

end RegularDirection

theorem transgression_prime_regular {C : Y → Fin n → Components E}
    (D : ∀ i, RegularDirection ν (fun y => C y i))
    (h : ∀ i, Continuous (fun y => (D i).R y + (D i).B y)) :
    (∫ y, Frame.prime C y ∂ν) - (∫ y, Frame.doublePrime C y ∂ν) =
      (∑ i, transgressedCoefficient ν (fun y => C y i) (D i).H (D i).ζ) +
      ∑ i, ∫ y, (D i).R y + (D i).B y ∂ν :=
  transgression_prime (c := C) (fun i => (D i).toPrimeDirection (h i))

section Base

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [CompactSpace S] {μ : Measure S} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {X : S → Type*} [∀ s, TopologicalSpace (X s)] [∀ s, MeasurableSpace (X s)]
    [∀ s, CompactSpace (X s)] [∀ s, OpensMeasurableSpace (X s)]
    {vol : (s : S) → Measure (X s)} [∀ s, IsFiniteMeasureOnCompacts (vol s)]
    [∀ s, (vol s).IsOpenPosMeasure]
    {C : (s : S) → X s → Fin n → Components E}

/-- The degree criterion for Theorem 5.32 with compact fiber input.
Pointwise curvature cancellation precedes the regularity argument. -/
theorem transgressed_degree_regular (hn : 0 < n)
    (D : ∀ s i, RegularDirection (vol s) (fun x => C s x i))
    (h : ∀ s i x, (D s i).R x + (D s i).B x = 0)
    (hp : Continuous (fun s => ∫ x, Frame.prime (C s) x ∂vol s))
    (hq : Continuous (fun s => ∫ x, Frame.doublePrime (C s) x ∂vol s)) :
    let d := transgressedDegree (C := C) μ (fun s i => (D s i).harmonic (h s i))
    ((∀ s, Frame.Flat (C s)) → d = 0) ∧
    ((∀ s, Frame.Higgs (C s)) → 0 ≤ d ∧ ((∀ s, Frame.Flat (C s)) ↔ d = 0)) := by
  apply transgressed_degree_criterion (C := C) hn
    (fun s i => (D s i).harmonic (h s i)) h hp hq
  exact fun s => continuous_finsetSum _ (fun i _ => (D s i).prime)

end Base

end NonlinearBKNMorphism.Transgression

