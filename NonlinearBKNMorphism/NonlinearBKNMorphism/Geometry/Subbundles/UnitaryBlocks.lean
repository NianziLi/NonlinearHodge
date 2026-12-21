module
public import NonlinearBKNMorphism.Geometry.Subbundles.Invariant
public import Mathlib.Tactic.Module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Real unitary gauges for harmonic subbundles

The two real arguments are a tangent vector and its image under the complex
structure. The factor of two between these arguments and Wirtinger arguments
is retained in the trace identities for the Chern form and the Higgs field.
-/

@[expose] public noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Adapted

open Complex Matrix
open scoped Matrix

abbrev Mat (U V : Type*) := Matrix (U ⊕ V) (U ⊕ V) ℂ

variable {U V : Type*}

/-- The (1,0) and (0,1) parts evaluated on the first real vector. -/
def part (c d : Mat U V) : Mat U V := (2 : ℂ)⁻¹ • (c - I • d)
def anti (c d : Mat U V) : Mat U V := (2 : ℂ)⁻¹ • (c + I • d)

/-- Unitarity forces the second fundamental forms of complementary
summands to be negative adjoints of opposite type. -/
theorem anti_eq (c d : Mat U V) (hc : cᴴ = -c) (hd : dᴴ = -d) :
    anti c d = -(part c d)ᴴ := by
  simp [part, anti, conjTranspose_smul, hc, hd, smul_neg, sub_eq_add_neg, add_comm]

theorem anti_lower (c d : Mat U V) (hc : cᴴ = -c) (hd : dᴴ = -d) :
    (anti c d).toBlocks₂₁ = -(part c d).toBlocks₁₂ᴴ := by
  rw [anti_eq c d hc hd]
  rfl

/-- Reconstruct the real unitary connection from its (1,0) part. -/
def skew (a : Mat U V) := a - aᴴ
def symm (t : Mat U V) := t + tᴴ

theorem skew_part (c d : Mat U V) (hc : cᴴ = -c) (hd : dᴴ = -d) :
    skew (part c d) = c := by
  rw [skew, sub_eq_add_neg, ← anti_eq c d hc hd, part, anti]
  module

theorem skew_I (a : Mat U V) : skew (I • a) = I • (a + aᴴ) := by
  simp [skew, conjTranspose_smul, smul_add]

theorem symm_I (t : Mat U V) : symm (I • t) = I • (t - tᴴ) := by
  simp [symm, conjTranspose_smul, sub_eq_add_neg]

def pair (a t : Mat U V) : Slice U V := ⟨fun _ => a, fun _ => t⟩

variable [Fintype U] [Fintype V]

omit [Fintype U] [Fintype V] in
theorem flat_real (a t : Mat U V) :
    (pair a t).Flat ↔ (skew a + symm t).toBlocks₂₁ = 0 ∧
      (skew (I • a) + symm (I • t)).toBlocks₂₁ = 0 := by
  rw [skew_I, symm_I]
  let x := (a + t).toBlocks₂₁
  let y := (-aᴴ + tᴴ).toBlocks₂₁
  have h₁ : (skew a + symm t).toBlocks₂₁ = x + y := by
    change (a - aᴴ + (t + tᴴ)).toBlocks₂₁ = ((a + t) + (-aᴴ + tᴴ)).toBlocks₂₁
    congr 1
    abel
  have h₂ : (I • (a + aᴴ) + I • (t - tᴴ)).toBlocks₂₁ = I • (x - y) := by
    change _ = (I • ((a + t) - (-aᴴ + tᴴ))).toBlocks₂₁
    rw [← smul_add, show a + aᴴ + (t - tᴴ) = a + t - (-aᴴ + tᴴ) by abel]
  rw [h₁, h₂]
  change (x = 0 ∧ y = 0) ↔ _
  constructor
  · rintro ⟨hx, hy⟩
    simp [hx, hy]
  · rintro ⟨h, k⟩
    have xy := sub_eq_zero.mp ((smul_eq_zero.mp k).resolve_left I_ne_zero)
    rw [xy, ← two_smul ℂ] at h
    have hy := (smul_eq_zero.mp h).resolve_left (by norm_num)
    exact ⟨xy.trans hy, hy⟩

def bracket (a b : Mat U V) := a * b - b * a

theorem skew_bracket (a : Mat U V) :
    bracket (skew a) (skew (I • a)) = (2 * I) • bracket a aᴴ := by
  rw [skew_I]
  simp only [bracket, skew, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_sub]
  module

theorem symm_bracket (t : Mat U V) :
    bracket (symm t) (symm (I • t)) = -(2 * I) • bracket t tᴴ := by
  rw [symm_I]
  simp only [bracket, symm, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_sub]
  module

/-- The Hitchin equation on a real complex line. Here dC is the exterior
derivative of the full unitary connection matrix. -/
def Hitchin (a t dC : Mat U V) : Prop :=
  dC + bracket (skew a) (skew (I • a)) + bracket (symm t) (symm (I • t)) = 0

/-- Covariant closedness of the Higgs field on the same real pair. -/
def HolomorphicField (a t dT : Mat U V) : Prop :=
  dT + bracket (skew a) (I • t) - bracket (skew (I • a)) t = 0

theorem HolomorphicField.derivative {a t dT : Mat U V} (h : HolomorphicField a t dT) :
    dT = (2 * I) • bracket aᴴ t := by
  rw [HolomorphicField, sub_eq_zero, ← eq_sub_iff_add_eq, skew_I] at h
  rw [h]
  simp only [bracket, skew, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_sub]
  module

/-- Curvature of the induced unitary connection on the first summand. -/
def projectedCurvature (c d dC : Mat U V) : Matrix U U ℂ :=
  dC.toBlocks₁₁ + (c.toBlocks₁₁ * d.toBlocks₁₁ - d.toBlocks₁₁ * c.toBlocks₁₁)

omit [Fintype V] in
theorem projected_trace (c d dC : Mat U V) :
    (projectedCurvature c d dC).trace = dC.toBlocks₁₁.trace := by
  rw [projectedCurvature, trace_add, trace_sub, trace_mul_comm, sub_self, add_zero]

private theorem im_two_I (z : ℂ) : (2 * I * z).im = 2 * z.re := by
  rw [mul_assoc, two_mul, add_im, I_mul_im, two_mul]

theorem chern_eq {a t dC : Mat U V} (h : Hitchin a t dC) :
    -(projectedCurvature (skew a) (skew (I • a)) dC).trace.im / (2 * Real.pi) =
      ((pair a t).secondDefect - (pair a t).firstDefect) / Real.pi := by
  rw [Hitchin, skew_bracket, symm_bracket, add_eq_zero_iff_eq_neg, ← eq_sub_iff_add_eq,
    neg_smul, neg_neg] at h
  rw [projected_trace, h]
  change -((2 * I) • (t * tᴴ - tᴴ * t).toBlocks₁₁ -
    (2 * I) • (a * aᴴ - aᴴ * a).toBlocks₁₁).trace.im / _ =
    ((hs a.toBlocks₁₂ + hs t.toBlocks₂₁) - (hs a.toBlocks₂₁ + hs t.toBlocks₁₂)) / _
  rw [trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, sub_im, im_two_I,
    im_two_I, top_self, top_self]
  ring

theorem trace_of_flat {a t dT : Mat U V} (h : HolomorphicField a t dT)
    (hf : (pair a t).Flat) :
    dT.toBlocks₁₁.trace.im = -2 * (pair a t).secondDefect := by
  obtain ⟨ha,hb⟩ := (pair a t).flat_iff.mp hf
  change t.toBlocks₂₁ = -a.toBlocks₂₁ at ha
  change t.toBlocks₁₂ = a.toBlocks₁₂ at hb
  rw [h.derivative]
  change ((2 * I) • (aᴴ * t - t * aᴴ).toBlocks₁₁).trace.im =
    -2 * (hs a.toBlocks₁₂ + hs t.toBlocks₂₁)
  rw [trace_smul, smul_eq_mul, im_two_I, top_comm]
  change 2 * ((a.toBlocks₂₁ᴴ * t.toBlocks₂₁).trace -
    (t.toBlocks₁₂ * a.toBlocks₁₂ᴴ).trace).re = _
  rw [ha, hb, Matrix.mul_neg, trace_neg, trace_mul_comm a.toBlocks₁₂, hs, hs, conjTranspose_neg,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, sub_re, neg_re]
  ring

end NonlinearBKNMorphism.Subbundles.Adapted
