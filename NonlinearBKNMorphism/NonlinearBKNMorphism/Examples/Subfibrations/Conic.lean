import NonlinearBKNMorphism.Algebra.Hermitian.Normal
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# The smooth conic in the trivial projective family, Example 5.29

The two affine parametrizations cover all homogeneous representatives.
The Fubini–Study area is integrated in the affine coordinate z on the
conic, with the point at infinity omitted. Its density at infinity is
checked in the reciprocal chart.
-/

noncomputable section

namespace NonlinearBKNMorphism.Subexamples.Conic

open MeasureTheory Measure Real Filter Set
open scoped Topology ComplexConjugate

/-- The Fubini–Study Hermitian square in the chart [1 : x : y]. -/
def fs (x y a b : ℂ) : ℝ :=
  let g := 1 + ‖x‖^2 + ‖y‖^2
  (g * (‖a‖^2 + ‖b‖^2) - ‖conj x * a + conj y * b‖^2) / g^2

/-- Area density in the parameter on the parabola. -/
def rho (r : ℝ) : ℝ := (1 + 4 * r^2 + r^4) / (1 + r^2 + r^4)^2

theorem fs_restriction (z a : ℂ) :
    fs z (z^2) a (2*z*a) = rho ‖z‖ * ‖a‖^2 := by
  have fact : conj z * a + conj (z^2) * (2*z*a) =
      conj z * ((1 + 2 * ‖z‖^2 : ℝ) : ℂ) * a := by
    rw [map_pow, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  unfold fs rho
  simp only [fact, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + 2 * ‖z‖^2),
      norm_pow, Complex.norm_ofNat]
  have hx := show (‖z‖ ^ 2)^2 = ‖z‖ ^ 4 by ring
  simp only [hx]
  field_simp
  ring

theorem change_chart (z : ℂ) (hz : z ≠ 0) :
    rho ‖z⁻¹‖ * ‖-((z^2)⁻¹)‖^2 = rho ‖z‖ := by
  have hn := norm_ne_zero_iff.mpr hz
  rw [norm_neg, norm_inv, norm_inv, norm_pow]
  unfold rho
  field_simp
  ring

/-- An antiderivative of r times the area density. -/
def primitive (r : ℝ) := (r^2 + 2*r^4) / (2*(1 + r^2 + r^4))

theorem primitive_deriv (r : ℝ) : HasDerivAt primitive (r * rho r) r := by
  have h2 := (hasDerivAt_id' r).pow 2
  have h4 := (hasDerivAt_id' r).pow 4
  have h := (h2.add (h4.const_mul 2)).div (((h2.const_add 1).add h4).const_mul 2)
    (by dsimp; positivity)
  convert h using 1
  · rfl
  unfold rho
  dsimp
  field_simp
  ring

theorem primitive_limit : Tendsto primitive atTop (𝓝 1) := by
  have h := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have H : Tendsto (fun r : ℝ =>
      (r⁻¹^2 + 2) / (2*(r⁻¹^4 + r⁻¹^2 + 1))) atTop (𝓝 1) := by
    have L := ((h.pow 2).add_const 2).div
      ((((h.pow 4).add (h.pow 2)).add_const 1).const_mul 2) (by norm_num)
    norm_num at L
    simp only [inv_pow]
    exact L
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  unfold primitive
  field_simp

theorem radial : (∫ r in Ioi (0 : ℝ), r * rho r) = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun r _ => primitive_deriv r)
    (fun r (hr : 0 < r) => by unfold rho; positivity) primitive_limit
  simpa [primitive] using h

theorem area : (∫ z : ℂ, fs z (z^2) 1 (2*z*1)) = 2 * π := by
  simp_rw [fs_restriction, norm_one, one_pow, mul_one]
  calc
    _ = ∫ x in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, x.1 * rho x.1 := by
      rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
      simp_rw [Complex.norm_polarCoord_symm, smul_eq_mul]
      simp [rho, show ∀ r : ℝ, |r|^4 = r^4 from fun r => by
        rw [show 4 = 2*2 from rfl, pow_mul, sq_abs, pow_mul]]
    _ = (∫ r in Ioi (0 : ℝ), r * rho r) * ∫ _ in Ioo (-π) π, (1 : ℝ) := by
      rw [← setIntegral_prod_mul, volume_eq_prod]
      simp only [mul_one]
    _ = _ := by
      rw [radial, one_mul, integral_const, measureReal_restrict_apply MeasurableSet.univ,
        Set.univ_inter, volume_real_Ioo_of_le (by linarith [pi_nonneg]), smul_eq_mul]
      ring


/-- Each homogeneous representative lies either in the chart w₀ ≠ 0 or
in the reversed chart w₂ ≠ 0. The reversal changes the weights by a sign. -/
theorem two_charts (a b c : ℂ) (h : a*c = b^2) (nz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (a ≠ 0 ∧ c/a = (b/a)^2) ∨ (c ≠ 0 ∧ a/c = (b/c)^2) := by
  by_cases ha : a = 0
  · subst a
    have hb : b = 0 := by simpa using h.symm
    subst b
    have hc : c ≠ 0 := by simpa using nz
    exact Or.inr ⟨hc, by simp⟩
  exact Or.inl ⟨ha, by field_simp; linear_combination h⟩

theorem preserved (a b c t : ℂ) (h : a*c = b^2) :
    a*(t^2*c) = (t*b)^2 := by rw [mul_pow, ← h]; ring

def chart (z : ℂ) : ℂ × ℂ := (z, z^2)

theorem chart_derivative (z a : ℂ) :
    HasDerivAt (fun t : ℂ => chart (z + t * a)) (a, 2*z*a) 0 := by
  have h : HasDerivAt (fun t : ℂ => z + t*a) a 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const a).const_add z
  have h' : HasDerivAt (fun t : ℂ => (z + t*a)^2) (2*z*a) 0 := by
    simpa using! h.pow 2
  exact h.prodMk h'

abbrev Space := EuclideanSpace ℂ (Fin 3)

/-- The Plücker expression (W ∧ dW) / |W|² for W=(1,z,z²).
Its restriction to the tangent line has the Fubini–Study norm. -/
def plucker (z a b : ℂ) : Space :=
  (1 + ‖z‖^2 + ‖z‖^4 : ℝ)⁻¹ • !₂[a, b, z*b - z^2*a]

def tangent (z : ℂ) : Space := plucker z 1 (2*z*1)

theorem tangent_fs (z : ℂ) : ‖tangent z‖^2 = fs z (z^2) 1 (2*z*1) := by
  rw [fs_restriction, tangent, plucker, norm_smul, norm_inv,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖z‖^2 + ‖z‖^4), mul_pow,
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  rw [show z * (2*z*1) - z^2*1 = z^2 by ring]
  simp only [norm_one, norm_mul, norm_pow, Complex.norm_ofNat, rho]
  field_simp
  ring

theorem tangent_multiple (z a : ℂ) : plucker z a (2*z*a) = a • tangent z := by
  unfold tangent plucker
  rw [smul_comm a]
  apply congrArg
  ext i
  fin_cases i <;> simp <;> ring

def line (z : ℂ) : Submodule ℂ Space := Submodule.span ℂ {tangent z}

theorem mem_line (z a : ℂ) : plucker z a (2*z*a) ∈ line z := by
  rw [tangent_multiple]
  exact (line z).smul_mem a (Submodule.subset_span (Set.mem_singleton _))

/-- Differentiate the diagonal action through the identity. In the
reversed chart its weights are obtained by taking ε = -1. -/
theorem infinitesimal_action (z ε s : ℂ) :
    HasDerivAt (fun t : ℂ => ((1+t*(ε*s))*z, (1+t*(ε*s))^2*z^2))
      (ε*s*z, ε*s*(2*z^2)) 0 := by
  have eq : (fun t : ℂ => ((1+t*(ε*s))*z, (1+t*(ε*s))^2*z^2)) =
      fun t : ℂ => chart (z + t*(ε*s*z)) := by
    funext t
    apply Prod.ext <;> simp only [chart] <;> ring
  rw [eq, show ε*s*(2*z^2) = 2*z*(ε*s*z) by ring]
  exact chart_derivative _ _

/-- At a tangent (s,a), s is the horizontal coefficient and a the conic
coefficient. Use ε=1 on the first chart and ε=-1 on the reversed chart. -/
def operators (z ε s a : ℂ) : Components Space :=
  let p := plucker z a (2*z*a)
  let t := plucker z (ε*s*z) (ε*s*(2*z^2))
  ⟨p, 0, t, t⟩

theorem normal_operators (z ε s a : ℂ) :
    ((operators z ε s a).normal (line z)).IsHiggs ∧
      ((operators z ε s a).normal (line z)).IsFlat := by
  have hp : (operators z ε s a).p ∈ line z := mem_line _ _
  have ht : (operators z ε s a).t ∈ line z := by
    change plucker z (ε*s*z) (ε*s*(2*z^2)) ∈ line z
    rw [show ε*s*(2*z^2) = 2*z*(ε*s*z) by ring]
    exact mem_line _ _
  rw [Components.normal_higgs_iff, Components.normal_flat_iff]
  exact ⟨⟨(line z).zero_mem, ht⟩, (line z).sub_mem hp ht, (line z).sub_mem (line z).zero_mem ht⟩

theorem tangent_correction (z ε s a : ℂ) :
    (operators z ε s a).correction (line z) = -‖plucker z a (2*z*a)‖^2 := by
  have h := (line z).starProjection_eq_self_iff.mpr (mem_line z a)
  simp [Components.correction, operators, h]

variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]

/-- Product integration with a base of area one. -/
def ambientDegree : ℝ := ∫ _ : S, ∫ z : ℂ, fs z (z^2) 1 (2*z*1) ∂volume ∂μ

def tangentDegree : ℝ :=
  ∫ _ : S, ∫ z : ℂ, ‖(line z).starProjection (operators z 1 0 1).p‖^2 ∂volume ∂μ

/-- The tangential (0,1)-form vanishes and the two projected Higgs
norms coincide, before taking the integral. -/
theorem other_terms (z ε s a : ℂ) :
    ((operators z ε s a).proj (line z)).q = 0 ∧
    ‖((operators z ε s a).proj (line z)).t‖^2 -
      ‖((operators z ε s a).proj (line z)).b‖^2 = 0 := by
  simp [Components.proj, operators]

theorem example529 :
    (∀ z ε s a, ((operators z ε s a).normal (line z)).IsHiggs ∧
      ((operators z ε s a).normal (line z)).IsFlat) ∧
    ambientDegree μ = 2 * π ∧ tangentDegree μ = 2 * π ∧
    ambientDegree μ - tangentDegree μ = 0 := by
  have he (z : ℂ) :
      ‖(line z).starProjection (operators z 1 0 1).p‖^2 = fs z (z^2) 1 (2*z*1) := by
    change ‖(line z).starProjection (plucker z 1 (2*z*1))‖^2 = _
    rw [(line z).starProjection_eq_self_iff.mpr (mem_line z 1)]
    exact tangent_fs z
  refine ⟨normal_operators, ?_⟩
  simp only [ambientDegree, tangentDegree, he, area]
  simp

end NonlinearBKNMorphism.Subexamples.Conic
