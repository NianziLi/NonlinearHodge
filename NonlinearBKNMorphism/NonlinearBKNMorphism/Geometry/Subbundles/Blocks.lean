module
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Subbundles of harmonic vector bundles in adapted unitary frames

We give a direct local proof of the identities used for Lemmas 4.23 and
4.24. The two matrix functions are restricted to a coordinate complex
line through the given point, with the point at zero. The first summand
of the index type corresponds to the subbundle. Since the frame is
unitary, the (0,1) coefficient of the Chern connection is minus the
adjoint of its (1,0) coefficient. The conjugate Higgs field has the
opposite sign convention, namely the positive adjoint.
-/
@[expose] public noncomputable section
namespace NonlinearBKNMorphism.Subbundles

open Matrix Complex
open scoped Matrix

variable {U V : Type*}

/-- Wirtinger derivatives along the coordinate line, evaluated at the base point. -/
def dz (A : ℂ → Matrix U V ℂ) : Matrix U V ℂ :=
  Matrix.of fun i j =>
    let d := fderiv ℝ (fun z => A z i j) 0
    (d 1 - I * d I) / 2

def dbar (A : ℂ → Matrix U V ℂ) : Matrix U V ℂ :=
  Matrix.of fun i j =>
    let d := fderiv ℝ (fun z => A z i j) 0
    (d 1 + I * d I) / 2

variable [Fintype U] [Fintype V]

/-- Squared Hilbert–Schmidt norm, with no normalization by rank. -/
def hs (A : Matrix V U ℂ) : ℝ := (Aᴴ * A).trace.re

theorem hs_sum (A : Matrix V U ℂ) :
    hs A = ∑ i, ∑ j, Complex.normSq (A j i) := by
  simp only [hs, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, star_def, re_sum,
    mul_re, conj_re, conj_im, normSq_apply]
  simp [sub_eq_add_neg]

theorem hs_nonneg (A : Matrix V U ℂ) : 0 ≤ hs A := by
  rw [hs_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normSq_nonneg _

@[simp] theorem hs_zero_iff {A : Matrix V U ℂ} : hs A = 0 ↔ A = 0 := by
  rw [hs_sum, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => normSq_nonneg _)]
  simp only [Finset.mem_univ, forall_const, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => normSq_nonneg _), normSq_eq_zero]
  exact ⟨fun h => Matrix.ext fun i j => h j i, fun h i j => by rw [h]; rfl⟩

theorem top_mul (A B : Matrix (U ⊕ V) (U ⊕ V) ℂ) :
    (A * B).toBlocks₁₁ = A.toBlocks₁₁ * B.toBlocks₁₁ + A.toBlocks₁₂ * B.toBlocks₂₁ := by
  ext i j
  simp only [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, of_apply, Matrix.mul_apply, Matrix.add_apply,
    Fintype.sum_sum_type]

theorem top_comm (A B : Matrix (U ⊕ V) (U ⊕ V) ℂ) :
    (A * B - B * A).toBlocks₁₁.trace =
      (A.toBlocks₁₂ * B.toBlocks₂₁).trace - (B.toBlocks₁₂ * A.toBlocks₂₁).trace := by
  change ((A * B).toBlocks₁₁ - (B * A).toBlocks₁₁).trace = _
  rw [top_mul, top_mul, trace_sub, trace_add, trace_add, trace_mul_comm A.toBlocks₁₁]
  abel

theorem top_self (A : Matrix (U ⊕ V) (U ⊕ V) ℂ) :
    (A * Aᴴ - Aᴴ * A).toBlocks₁₁.trace.re = hs A.toBlocks₁₂ - hs A.toBlocks₂₁ := by
  rw [top_comm, sub_re, trace_mul_comm A.toBlocks₁₂]
  rfl

/-- Curvature evaluated on the ordered pair (∂z, ∂z̄). -/
def curvature (A : ℂ → Matrix U U ℂ) : Matrix U U ℂ :=
  -dz (fun z => (A z)ᴴ) - dbar A - (A 0 * (A 0)ᴴ - (A 0)ᴴ * A 0)

/-- The projected connection in an adapted frame. -/
def induced (A : ℂ → Matrix (U ⊕ V) (U ⊕ V) ℂ) : ℂ → Matrix U U ℂ :=
  fun z => (A z).toBlocks₁₁

/-- Trace of the Gauss formula, including both types of second fundamental form. -/
theorem gauss (A : ℂ → Matrix (U ⊕ V) (U ⊕ V) ℂ) :
    (curvature A).toBlocks₁₁.trace.re =
      (curvature (induced A)).trace.re - hs (A 0).toBlocks₁₂ + hs (A 0).toBlocks₂₁ := by
  let C := -dz (fun z => (induced A z)ᴴ) - dbar (induced A)
  change (C - (A 0 * (A 0)ᴴ - (A 0)ᴴ * A 0).toBlocks₁₁).trace.re =
    (C - (induced A 0 * (induced A 0)ᴴ - (induced A 0)ᴴ * induced A 0)).trace.re - _ + _
  rw [trace_sub C, trace_sub C, trace_sub (induced A 0 * _), trace_mul_comm (induced A 0), sub_self, sub_zero,
    sub_re, top_self]
  ring

/-- A pair of local coefficient functions in an adapted unitary frame. -/
structure Slice (U V : Type*) where
  A : ℂ → Matrix (U ⊕ V) (U ⊕ V) ℂ
  θ : ℂ → Matrix (U ⊕ V) (U ⊕ V) ℂ

namespace Slice

variable (c : Slice U V)

def Hitchin : Prop :=
  curvature c.A + (c.θ 0 * (c.θ 0)ᴴ - (c.θ 0)ᴴ * c.θ 0) = 0

def HolomorphicField : Prop :=
  dbar c.θ - ((c.A 0)ᴴ * c.θ 0 - c.θ 0 * (c.A 0)ᴴ) = 0

/-- The (0,1) part of the Chern connection and the Higgs field preserve F. -/
def Higgs : Prop :=
  (-(c.A 0)ᴴ).toBlocks₂₁ = 0 ∧ (c.θ 0).toBlocks₂₁ = 0

/-- Both types of the full connection preserve F. -/
def Flat : Prop :=
  (c.A 0 + c.θ 0).toBlocks₂₁ = 0 ∧ (-(c.A 0)ᴴ + (c.θ 0)ᴴ).toBlocks₂₁ = 0

omit [Fintype U] [Fintype V] in
theorem higgs_iff : c.Higgs ↔ (c.A 0).toBlocks₁₂ = 0 ∧ (c.θ 0).toBlocks₂₁ = 0 := by
  change (-(c.A 0).toBlocks₁₂ᴴ = 0 ∧ _) ↔ _
  rw [neg_eq_zero, conjTranspose_eq_zero]

omit [Fintype U] [Fintype V] in
theorem flat_iff : c.Flat ↔
    (c.θ 0).toBlocks₂₁ = -(c.A 0).toBlocks₂₁ ∧ (c.θ 0).toBlocks₁₂ = (c.A 0).toBlocks₁₂ := by
  change ((c.A 0).toBlocks₂₁ + (c.θ 0).toBlocks₂₁ = 0 ∧
    -(c.A 0).toBlocks₁₂ᴴ + (c.θ 0).toBlocks₁₂ᴴ = 0) ↔ _
  rw [add_eq_zero_iff_neg_eq, neg_add_eq_zero, conjTranspose_inj]
  tauto

def degreeDensity : ℝ := (curvature (induced c.A)).trace.re

/-- Real coefficient of the trace of ∂̄θ_F, in the order dż ∧ dz. -/
def divergence : ℝ := (dbar (induced c.θ)).trace.re

def firstDefect : ℝ := hs (c.A 0).toBlocks₂₁ + hs (c.θ 0).toBlocks₁₂
def secondDefect : ℝ := hs (c.A 0).toBlocks₁₂ + hs (c.θ 0).toBlocks₂₁

theorem first_nonneg : 0 ≤ c.firstDefect := add_nonneg (hs_nonneg _) (hs_nonneg _)
theorem second_nonneg : 0 ≤ c.secondDefect := add_nonneg (hs_nonneg _) (hs_nonneg _)

theorem second_zero_iff : c.secondDefect = 0 ↔ c.Higgs := by
  rw [higgs_iff, secondDefect, add_eq_zero_iff_of_nonneg (hs_nonneg _) (hs_nonneg _),
    hs_zero_iff, hs_zero_iff]

theorem first_zero_iff (hg : c.Higgs) : c.firstDefect = 0 ↔ c.Flat := by
  obtain ⟨a,b⟩ := c.higgs_iff.mp hg
  rw [flat_iff, firstDefect, add_eq_zero_iff_of_nonneg (hs_nonneg _) (hs_nonneg _),
    hs_zero_iff, hs_zero_iff, a, b, eq_comm (a := 0), neg_eq_zero]

theorem degree_eq (h : c.Hitchin) : c.degreeDensity = c.secondDefect - c.firstDefect := by
  have ht := congrArg (fun M : Matrix (U ⊕ V) (U ⊕ V) ℂ => M.toBlocks₁₁.trace.re) h
  change ((curvature c.A).toBlocks₁₁ +
    (c.θ 0 * (c.θ 0)ᴴ - (c.θ 0)ᴴ * c.θ 0).toBlocks₁₁).trace.re = (0 : Matrix U U ℂ).trace.re at ht
  rw [trace_add, add_re, gauss, top_self, trace_zero, zero_re] at ht
  unfold degreeDensity secondDefect firstDefect
  linarith only [ht]

/-- The trace of the holomorphic-field equation gives a divergence.
For a flat subbundle both cross terms are nonpositive. -/
theorem divergence_eq (h : c.HolomorphicField) (hf : c.Flat) :
    c.divergence = -c.secondDefect := by
  obtain ⟨a,b⟩ := c.flat_iff.mp hf
  have ht := congrArg (fun M : Matrix (U ⊕ V) (U ⊕ V) ℂ => M.toBlocks₁₁.trace)
    (sub_eq_zero.mp h)
  change (dbar (induced c.θ)).trace =
    ((c.A 0)ᴴ * c.θ 0 - c.θ 0 * (c.A 0)ᴴ).toBlocks₁₁.trace at ht
  rw [top_comm] at ht
  change (dbar (induced c.θ)).trace =
    ((c.A 0).toBlocks₂₁ᴴ * (c.θ 0).toBlocks₂₁).trace -
    ((c.θ 0).toBlocks₁₂ * (c.A 0).toBlocks₁₂ᴴ).trace at ht
  rw [a, b, Matrix.mul_neg, trace_neg, trace_mul_comm (c.A 0).toBlocks₁₂] at ht
  rw [divergence, ht, secondDefect, a, hs, hs, conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    sub_re, neg_re]
  ring

end Slice
end NonlinearBKNMorphism.Subbundles
