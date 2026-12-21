import NonlinearBKNMorphism.Examples.Morphisms.Translation
import NonlinearBKNMorphism.Examples.Morphisms.Elliptic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# The noncompact source of Example 6.13

We write (s,w) for the two universal covering coordinates, z = exp w.
The first two deck generators are (1,log q) and (i,0), and the third
one is the logarithmic period (0,2πi). These define the actual quotient
used below. A surjective real height function detects noncompactness.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact

open Complex Filter InnerProductSpace
open scoped Topology
open NonlinearBKNMorphism.GraphDegree.Elliptic
open NonlinearBKNMorphism.GraphDegree.Translation

variable (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1)


/-- The equivariant map to the real logarithmic coordinate on the multiplicative group modulo its unit circle. -/
def potential (s : ℂ) : ℝ := Real.log q * s.re

theorem potential_harmonic (s : ℂ) : HarmonicAt (potential q) s := by
  have h : AnalyticAt ℂ (fun z : ℂ => (Real.log q : ℂ) * z) s := by fun_prop
  unfold potential
  simpa using h.harmonicAt_re

theorem potential_equivariant (s : ℂ) (m n : ℤ) :
    potential q (s + (m + n * I)) = potential q s + Real.log (q ^ m) := by
  rw [Real.log_zpow]
  simp [potential, add_mul, mul_comm]

/-- The (1,0) derivative uses ½(dφ(1) - i dφ(i)). -/
def partialPotential (s : ℂ) : ℂ :=
  ((fderiv ℝ (potential q) s 1 : ℝ) - I * (fderiv ℝ (potential q) s I : ℝ)) / 2

theorem higgs_coefficient (s z : ℂ) :
    -(partialPotential q s) * z = -(Real.log q : ℂ) / 2 * z := by
  have hd : fderiv ℝ (potential q) s = (Real.log q) • reCLM :=
    ((reCLM.hasFDerivAt (x := s)).const_mul (Real.log q)).fderiv
  rw [partialPotential, hd]
  simp [neg_div]

/-- The real symplectic form of the punctured plane. -/
def area (v w : ℂ) : ℝ := v.re * w.im - v.im * w.re

def moment (z : ℂ) : ℝ := (2 : ℝ)⁻¹ * (z.re ^ 2 + z.im ^ 2)

theorem moment_norm (z : ℂ) : moment z = ‖z‖ ^ 2 / 2 := by
  rw [moment, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem circle_hamiltonian (z v : ℂ) :
    area (I * z) v = -fderiv ℝ moment z v := by
  have h := (((reCLM.hasFDerivAt (x := z)).pow 2).add
    ((imCLM.hasFDerivAt (x := z)).pow 2)).const_mul (2 : ℝ)⁻¹
  unfold area moment
  simp only [Pi.add_apply, reCLM_apply, imCLM_apply] at h
  rw [h.fderiv]
  simp
  ring

def deck : AddSubgroup (ℂ × ℂ) where
  carrier := {p | p.1 ∈ square.lattice ∧ p.2 ∈ (periods q h₀ h₁).lattice ∧
    p.2.re = Real.log q * p.1.re}
  zero_mem' := ⟨square.lattice.zero_mem, (periods q h₀ h₁).lattice.zero_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨hx,hx',hx''⟩ ⟨hy,hy',hy''⟩
    exact ⟨square.lattice.add_mem hx hy, (periods q h₀ h₁).lattice.add_mem hx' hy',
      by simp [hx'', hy'', mul_add]⟩
  neg_mem' := by
    rintro x ⟨hx,hx',hx''⟩
    exact ⟨square.lattice.neg_mem hx, (periods q h₀ h₁).lattice.neg_mem hx',
      by simp [hx'']⟩

theorem deck_iff (p : ℂ × ℂ) :
    p ∈ deck q h₀ h₁ ↔ ∃ m n k : ℤ, p.1 = m + n * I ∧
      p.2 = m * (Real.log q : ℂ) + k * (2 * Real.pi * I) := by
  constructor
  · rintro ⟨hs,hw,he⟩
    obtain ⟨m,n,hm⟩ := PeriodPair.mem_lattice.mp hs
    obtain ⟨r,k,hr⟩ := PeriodPair.mem_lattice.mp hw
    have hs' : p.1 = m + n * I := by simpa [square] using hm.symm
    have hw' : p.2 = r * (Real.log q : ℂ) + k * (2 * Real.pi * I) := hr.symm
    have he' : (r : ℝ) * Real.log q = Real.log q * m := by simpa [hs', hw'] using he
    rw [mul_comm] at he'
    have e : (r : ℝ) = m := mul_left_cancel₀ (Real.log_neg h₀ h₁).ne he'
    have em : r = m := by exact_mod_cast e
    exact ⟨m,n,k,hs',em ▸ hw'⟩
  · rintro ⟨m,n,k,hs,hw⟩
    refine ⟨PeriodPair.mem_lattice.mpr ⟨m,n,?_⟩, PeriodPair.mem_lattice.mpr ⟨m,k,?_⟩, ?_⟩
    · simp [square, hs]
    · exact hw.symm
    · simp [hs, hw, mul_comm]

abbrev Source := (ℂ × ℂ) ⧸ deck q h₀ h₁

def point : ℂ × ℂ →+ Source q h₀ h₁ := QuotientAddGroup.mk' _

theorem same (p r : ℂ × ℂ) :
    point q h₀ h₁ p = point q h₀ h₁ r ↔ r - p ∈ deck q h₀ h₁ := by
  change QuotientAddGroup.mk p = (QuotientAddGroup.mk r : Source q h₀ h₁) ↔ _
  rw [QuotientAddGroup.eq, sub_eq_neg_add]

def projection : Source q h₀ h₁ → Torus :=
  Quotient.lift (fun p => πT p.1) (by
    intro p r h
    exact (same_point _ _).mpr (((same q h₀ h₁ p r).mp (Quotient.sound h)).1))

def height : Source q h₀ h₁ → ℝ :=
  Quotient.lift (fun p => p.2.re - Real.log q * p.1.re) (by
    intro p r h
    have he := ((same q h₀ h₁ p r).mp (Quotient.sound h)).2.2
    simp only [Prod.snd_sub, Prod.fst_sub, sub_re, mul_sub] at he
    linarith)

theorem height_surjective : Function.Surjective (height q h₀ h₁) := by
  intro t
  refine ⟨point q h₀ h₁ (0,t), ?_⟩
  change (t : ℂ).re - Real.log q * (0 : ℂ).re = t
  simp

theorem height_continuous : Continuous (height q h₀ h₁) := by
  unfold height
  apply Continuous.quotient_lift
  fun_prop

theorem noncompact : ¬ CompactSpace (Source q h₀ h₁) := by
  intro h
  have hcmp := isCompact_range (height_continuous q h₀ h₁)
  rw [(height_surjective q h₀ h₁).range_eq] at hcmp
  exact noncompact_univ ℝ hcmp

def morphism : Source q h₀ h₁ → Torus × POne :=
  Quotient.lift (fun p => (πT p.1, ellipticMap (periods q h₀ h₁) p.2)) (by
    intro p r h
    have he := (same q h₀ h₁ p r).mp (Quotient.sound h)
    refine Prod.ext ((same_point _ _).mpr he.1) ?_
    exact (by simpa using
      (ellipticMap_periodic (periods q h₀ h₁) p.2 (r.2 - p.2) he.2.1).symm))

theorem over_base (p : Source q h₀ h₁) :
    (morphism q h₀ h₁ p).1 = projection q h₀ h₁ p := by
  induction p using QuotientAddGroup.induction_on with
  | _ p => rfl

/-- Parallel transport keeps z fixed in the flat trivialization. -/
theorem flat (s t w : ℂ) :
    (morphism q h₀ h₁ (point q h₀ h₁ (s,w))).2 =
    (morphism q h₀ h₁ (point q h₀ h₁ (t,w))).2 := rfl

theorem in_trivialization (s w : ℂ) :
    morphism q h₀ h₁ (point q h₀ h₁ (s,w)) =
      (πT s, onPunctured q h₀ h₁ (Complex.exp w)) := by
  rw [onPunctured_exp]
  rfl

/-- Example 6.13, for the Higgs coefficient -(log q)z/2 and the zero
target coefficient. The nonzero defect is computed at a finite-chart
point of the projective line. -/
theorem example_6_13 :
    (∀ s, HarmonicAt (potential q) s) ∧
    (∀ (s : ℂ) (m n : ℤ), potential q (s + (m + n * I)) = potential q s + Real.log (q ^ (m : ℤ))) ∧
    ¬ CompactSpace (Source q h₀ h₁) ∧
    (∀ p, (morphism q h₀ h₁ p).1 = projection q h₀ h₁ p) ∧
    (∀ s t w, (morphism q h₀ h₁ (point q h₀ h₁ (s,w))).2 =
      (morphism q h₀ h₁ (point q h₀ h₁ (t,w))).2) ∧
    (∀ z ≠ 0, HolomorphicAt (onPunctured q h₀ h₁) z) ∧
    (∃ (z : ℂ) (g : ℂ → ℂ), z ≠ 0 ∧
      (∀ᶠ t in 𝓝 z, onPunctured q h₀ h₁ t = some (g t)) ∧
      DifferentiableAt ℂ g z ∧ ∀ s, deriv g z * (-(partialPotential q s) * z) ≠ 0) := by
  refine ⟨potential_harmonic q, potential_equivariant q, noncompact q h₀ h₁, over_base q h₀ h₁, flat q h₀ h₁,
    holomorphic_onPunctured q h₀ h₁, ?_⟩
  obtain ⟨z,g,hz,he,hd,hne⟩ := nonzero_higgs_defect q h₀ h₁
  refine ⟨z,g,hz,he,hd,fun s => ?_⟩
  rw [higgs_coefficient]
  exact hne

end NonlinearBKNMorphism.GraphDegree.Noncompact
