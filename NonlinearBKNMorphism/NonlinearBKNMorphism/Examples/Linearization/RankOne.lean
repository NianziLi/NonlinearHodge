module

public import NonlinearBKNMorphism.Geometry.HarmonicMetric.Harmonic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# A nonzero test of the linearization theorem

The trivial line over ℂ has H = 0 and θ = z ∂z ds, with the Euclidean metric.
The zero section is Higgs and flat while the linearized Higgs field is the
identity in direction 1. In particular, the two signs of the connection in
the proof of Theorem `thm:hE_harmonic` give distinct connection matrices.
-/

@[expose] public section
noncomputable section

open Filter ContinuousLinearMap VectorField
open scoped Topology InnerProduct ComplexConjugate

namespace NonlinearBKNMorphism.HarmonicMetric.RankOne

def coeff (c : ℂ) : FieldCoeff ℂ ℂ := fun p => c * p.2

def line : Chart ℂ ℂ where
  H := 0
  T := {
    toFun := coeff
    map_add' := by intro v w; funext p; exact add_mul v w p.2
    map_smul' := by intro c v; funext p; exact mul_assoc c v p.2
  }
  U := {
    toFun := fun v => coeff (conj v)
    map_add' := by intro v w; funext p; simp [coeff, add_mul]
    map_smul' := by intro c v; funext p; simp [coeff, mul_assoc]
  }
  g := fun _ _ u v => (inner ℂ u v).re

lemma coeff_regular (s c : ℂ) : Regular (coeff c) s := by
  constructor
  · unfold coeff
    fun_prop
  · exact Eventually.of_forall fun t => by
      change DifferentiableAt ℂ (fun z : ℂ => c * z) 0
      fun_prop

lemma fiber_deriv (c p v : ℂ) :
    fderiv ℝ (fun z : ℂ => c * z) p v = c * v := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) p).const_smul c
  exact DFunLike.congr_fun h.fderiv v

lemma killing (c : ℂ) (hc : conj c = -c) (s p u v : ℂ) :
    metricLie (line.g s) (fun z => c * z) p u v = 0 := by
  have e : inner ℂ (c * u) v + inner ℂ u (c * v) = 0 := by
    rw [RCLike.inner_apply, RCLike.inner_apply, map_mul, hc]
    ring
  simp only [metricLie, lieBracket, fiber_deriv, fderiv_const_apply, zero_apply, zero_sub,
    line, inner_neg_right, inner_neg_left, Complex.neg_re, sub_neg_eq_add, zero_add]
  rw [← Complex.add_re, e, Complex.zero_re]

lemma part_zero (v : ℂ) : part01 line.H v = 0 := by
  simp [part01, line]

lemma total (v : ℂ) : line.flatLift v = coeff (v + conj v) := by
  funext p
  simp [Chart.flatLift, line, coeff, add_mul]

lemma adapted (s : ℂ) : line.AdaptedAt s := by
  constructor
  · exact fun _ _ => rfl
  · intro v a b
    have ez : fiber (line.H v) s = fun _ => 0 := rfl
    rw [ez]
    simp [line, metricLie, lieBracket]
  · intro v
    have e : line.H v = coeff 0 := by funext p; simp [line, coeff]
    rw [e]
    exact coeff_regular s 0
  · exact fun v => coeff_regular s v
  · exact fun v => coeff_regular s (conj v)
  · intro v
    have hc : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]
    let a := (v - conj v) / 2
    let b := -Complex.I * (v + conj v) / 2
    refine ⟨fun z => a*z, fun z => b*z, ?_, ?_, by fun_prop, by fun_prop,
      killing a ?_ s 0, killing b ?_ s 0⟩
    · funext z
      change v * z = a * z + Complex.I * (b * z)
      unfold a b
      linear_combination (norm := ring) (z * (v + conj v) / 2) * Complex.I_sq
    · funext z
      change conj v * z = -(a * z) + Complex.I * (b * z)
      unfold a b
      linear_combination (norm := ring) (z * (v + conj v) / 2) * Complex.I_sq
    · simp [a,hc]; ring
    · simp [b,hc]; ring

lemma higgs_flat (s : ℂ) : line.HiggsFlatAt s := by
  constructor
  · intro v
    rw [part_zero]
    rfl
  · intro v
    exact mul_zero v
  · intro v
    rw [total]
    exact mul_zero _

lemma coeff_deriv (c : ℂ) (p v : ℂ × ℂ) :
    fderiv ℝ (coeff c) p v = c * v.2 := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_smul c
  exact DFunLike.congr_fun h.fderiv v

lemma coeff_base (c v : ℂ) : base (coeff c) v = 0 := by
  funext p
  simp [base, coeff_deriv]

lemma coeff_bracket (a b : ℂ) : vbracket (coeff a) (coeff b) = 0 := by
  funext p
  simp only [vbracket, act, Pi.sub_apply, coeff_deriv, Pi.zero_apply]
  change b * (a * p.2) - a * (b * p.2) = 0
  ring

lemma flat (s v w : ℂ) : curvature line.flatLift v w (s,0) = 0 ∧
    ∀ᶠ z in 𝓝 (0:ℂ), curvature line.flatLift v w (s,z) = 0 := by
  simp [curvature, total, coeff_base, coeff_bracket]

lemma nonlinear_higgs (s : ℂ) : HiggsAt (part01 line.H) line.T s := by
  have e : (0 : FieldCoeff ℂ ℂ) = coeff 0 := by funext p; simp [coeff]
  have e' : ∀ v, line.T v = coeff v := fun _ => rfl
  constructor
  · intro v w
    rw [part_zero, part_zero, e]
    simp [dbar, coeff_base, coeff_bracket]
  · intro v w
    rw [part_zero, e, e']
    simp [dbar, coeff_base, coeff_bracket]
  · intro v w
    simp [e', coeff_bracket]

/-- A simultaneous witness for all the inputs of the local theorem. -/
theorem harmonic (s : ℂ) : line.HarmonicAt s :=
  Chart.hE_harmonic (Eventually.of_forall adapted) (Eventually.of_forall higgs_flat)
    (fun v w => (flat s v w).2) (nonlinear_higgs s)

theorem nonzero (s : ℂ) : line.higgs 1 s 1 = 1 ∧
    line.associated 1 s 1 = 2 ∧ (-lin line.flatLift) 1 s 1 = -2 := by
  have h (c : ℂ) : jet (coeff c) s 1 = c := by
    have d := (hasFDerivAt_id (𝕜 := ℂ) (0:ℂ)).const_smul c
    exact (DFunLike.congr_fun d.fderiv (1:ℂ)).trans (mul_one c)
  have hT : line.higgs 1 s 1 = 1 := h 1
  have hU : lin line.U 1 s 1 = 1 := (h (conj 1)).trans (map_one _)
  have hH : line.chern 1 s 1 = 0 := by
    have ez : line.H 1 = coeff 0 := by funext p; simp [line, coeff]
    simp only [Chart.chern, Pi.neg_apply, neg_apply, lin, ez, h, neg_zero]
  have he := (harmonic s).adjoint 1
  refine ⟨hT, ?_, ?_⟩
  · rw [Chart.associated, ← he, add_apply, add_apply, hT, hU, hH]
    norm_num
  · simp only [Pi.neg_apply, neg_apply, lin, total, h]
    norm_num

end NonlinearBKNMorphism.HarmonicMetric.RankOne
