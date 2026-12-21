import NonlinearBKNMorphism.Analysis.ChernLu.TensorGluing
import Batteries.Tactic.OpenPrivate

/-!
# The torsion commutator on sections

Project each slot of the real three-form dΩ onto one of the two complex
types. Contracting its (2,1) or (1,2) part gives the action of τ or τbar
on sections. We use the Hermitian adjoint of this multiplication and
the graded commutator on degrees zero and one. Its degree-zero pairing
recovers the two Lee terms in the integrated formula.
-/

noncomputable section

namespace NonlinearBKNMorphism.ChernLu

open Bochner Complex Coupling MeasureTheory
open scoped Manifold Topology ContDiff

namespace Torsion

section Mixed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Evaluate on (X + ia JX)/2 and (Y + ib JY)/2 after complexification. -/
def twoSlots (B : Coupling.TwoForm E) (a b : ℝ) (X Y : E) : ℂ :=
  ((B ![X,Y] : ℂ) + (a : ℂ) * I * (B ![I • X,Y] : ℂ) +
    (b : ℂ) * I * (B ![X,I • Y] : ℂ) -
    (a : ℂ) * (b : ℂ) * (B ![I • X,I • Y] : ℂ)) / 4

private theorem twoSlots_plane (B : Coupling.TwoForm E) (a b : ℝ) (X : E) :
    twoSlots B a b X (I • X) =
      (1 - (a:ℂ) * (b:ℂ)) * (B ![X,I • X] : ℂ) / 4 := by
  have diag (Y : E) : B ![Y,Y] = 0 :=
    B.map_eq_zero_of_eq ![Y,Y] (i := 0) (j := 1) rfl (by decide)
  have neg (Y : E) : B ![Y,-X] = -B ![Y,X] :=
    map_neg (Graphs.Hamiltonian.bilinear B Y) X
  simp only [twoSlots, smul_smul, I_mul_I, neg_one_smul, neg, diag,
    swap_two B (I • X) X, neg_neg, neg_zero, ofReal_zero]
  ring

variable (T : E [⋀^Fin 3]→L[ℝ] ℝ)

/-- Evaluate on three projected arguments with independent types. -/
def threeSlots (a b c : ℝ) (X Y Z : E) : ℂ :=
  (twoSlots (T.curryLeft X) b c Y Z +
    (a:ℂ) * I * twoSlots (T.curryLeft (I • X)) b c Y Z) / 2

/-- Sum the three placements of the exceptional type. For k = −1
this selects (2,1), and for k = 1 it selects (1,2). -/
def mixed (k : ℝ) (X Y Z : E) : ℂ :=
  threeSlots T (-k) k k X Y Z + threeSlots T k (-k) k X Y Z +
    threeSlots T k k (-k) X Y Z

theorem mixed_plane (k : ℝ) (hk : k ^ 2 = 1) (Z X : E) :
    mixed T k Z X (I • X) =
      ((T ![Z,X,I • X] : ℂ) + (k:ℂ) * I * (T ![I • Z,X,I • X] : ℂ)) / 2 := by
  have h : (k : ℂ) * k = 1 := by
    rw [← ofReal_mul, ← pow_two, hk, ofReal_one]
  have ht (Y : E) : T.curryLeft Y ![X,I • X] = T ![Y,X,I • X] := rfl
  simp only [mixed, threeSlots, twoSlots_plane, ht, ofReal_neg, neg_mul, mul_neg, h]
  ring

end Mixed

section Operator

variable {W : Type*} {n : ℕ} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W]

/-- Multiplication by a one-form. On degree zero the term
(∂Ω)∧Λ vanishes, so [Λ,(∂Ω)∧] acts by the coefficient Λ(∂Ω). -/
def multiply (L : Fin n → ℂ) : W →L[ℂ] Columns (Fin n) W :=
  LinearMap.toContinuousLinearMap {
    toFun a := WithLp.toLp 2 (fun j => L j • a)
    map_add' a b := by
      ext j
      exact smul_add (L j) a b
    map_smul' z a := by
      ext j
      exact smul_comm (L j) z a }

theorem adjoint_pair (L : Fin n → ℂ) (a : W) (u : Columns (Fin n) W) :
    (inner ℂ (ContinuousLinearMap.adjoint (multiply L) u) a).re =
      ∑ j, (inner ℂ (u j) (L j • a)).re := by
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, re_sum]
  rfl

end Operator

end Torsion

namespace Frame

section Degrees

variable {E M V T : Type*} {n : ℕ} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {B : M → Module.Basis (Fin n) ℂ E} {v : M → Fin n → V}
    {p : M} (s : Frame B v p T)

local notation "F" => Columns (Fin n) V
local notation "One" => Columns (Fin n) (Columns (Fin n) V)
local notation "Forms" => (E → F × One)

/-- The degree-zero to degree-one block of ∇' or ∇''. -/
def typeDerivative (k : ℝ) (u : Forms) (x : E) : F × One :=
  (0, WithLp.toLp 2 fun j => (2:ℂ)⁻¹ •
    (s.dx j (fun y => (u y).1) x + (k:ℂ) • I • s.dy j (fun y => (u y).1) x))

variable [FiniteDimensional ℂ V]

/-- The degree-one to degree-zero block of the adjoint torsion operator. -/
def torsionAdjoint (L : E → Fin n → ℂ) (u : Forms) (x : E) : F × One :=
  (ContinuousLinearMap.adjoint (Torsion.multiply (L x)) (u x).2, 0)

/-- Both operators have odd degree. -/
def gradedCommutator {X : Type*} [Add X] (P Q : X → X) (u : X) : X :=
  P (Q u) + Q (P u)

/-- The graded commutator evaluated on the section a in degree zero. -/
def torsionBracket (k : ℝ) (L : E → Fin n → ℂ) (x : E) : F :=
  (gradedCommutator (s.typeDerivative k) (torsionAdjoint L)
    (fun y => (s.a y, 0)) x).1

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem torsionAdjoint_zero (L : E → Fin n → ℂ) (a : E → F) :
    torsionAdjoint L (fun y => (a y, 0)) = 0 := by
  funext y
  simp [torsionAdjoint]

omit [FiniteDimensional ℂ V] in
theorem typeDerivative_zero (k : ℝ) : s.typeDerivative k 0 = 0 := by
  funext y
  ext j
  · rfl
  · simp [typeDerivative, dx, dy, cov]

/-- No derivative of L occurs because τ* kills every zero-form. -/
theorem torsionBracket_eq (k : ℝ) (L : E → Fin n → ℂ) (x : E) :
    s.torsionBracket k L x =
      ContinuousLinearMap.adjoint (Torsion.multiply (L x))
        (WithLp.toLp 2 fun j => (2:ℂ)⁻¹ • (s.dx j s.a x + (k:ℂ) • I • s.dy j s.a x)) := by
  unfold torsionBracket gradedCommutator
  rw [torsionAdjoint_zero, typeDerivative_zero, zero_add]
  rfl

theorem torsionBracket_pair (k : ℝ) (L : E → Fin n → ℂ) (x : E) :
    (inner ℂ (s.torsionBracket k L x) (s.a x)).re =
      ∑ j, (inner ℂ ((2:ℂ)⁻¹ • (s.dx j s.a x + (k:ℂ) • I • s.dy j s.a x))
        (L x j • s.a x)).re := by
  rw [torsionBracket_eq, Torsion.adjoint_pair]

end Degrees

section Metric

open private contraction_apply from NonlinearBKNMorphism.Analysis.ChernLu.MetricGreen

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) 1 M] (Ω : Subfibrations.TwoForm E M)
    (hΩ : Subfibrations.Hermitian (baseComplex E M) Ω)

local notation "dimC" => Module.finrank ℂ E
local notation "frameΩ" => unitaryFrame Ω hΩ

/-- The coefficients of Λ(∂Ω) for k = −1 or Λ(∂bar Ω) for k = 1.
Each summand contracts the three-form on the real pair X,JX. -/
def lambdaType (k : ℝ) (p : M) (j : Fin dimC) : ℂ :=
  ∑ l, Torsion.mixed (extDeriv (Coupling.Global.plot Ω (chartAt E p).symm)
    (chartAt E p p)) k (frameΩ p j) (frameΩ p l) (I • frameΩ p l)

theorem lambdaType_eq (k : ℝ) (hk : k ^ 2 = 1) (p : M) (j : Fin dimC) :
    lambdaType Ω hΩ k p j = ((leeForm Ω hΩ p (frameΩ p j) : ℂ) +
      (k:ℂ) * I * (leeForm Ω hΩ p (I • frameΩ p j) : ℂ)) / 2 := by
  simp only [lambdaType, Torsion.mixed_plane _ k hk, leeForm, contraction_apply,
    ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]

variable [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {v : M → Fin (Module.finrank ℂ E) → V}
    (s : ∀ p, Frame (unitaryFrame Ω hΩ) v p (E × V))

local notation "F" => Columns (Fin (Module.finrank ℂ E)) V
local notation "center" => (fun p : M => chartAt E p p)

/-- The action of [∇',τ*] − [∇'',τbar*] on a section. The extension of
each coefficient away from the chart centre has no effect. -/
def torsionOperator (p : M) : F :=
  (s p).torsionBracket (-1) (lambdaType Ω hΩ (-1) ∘ (chartAt E p).symm) (center p) -
    (s p).torsionBracket 1 (lambdaType Ω hΩ 1 ∘ (chartAt E p).symm) (center p)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [T2Space M] [SecondCountableTopology M]

theorem bracket_pair_eq_lee (k : ℝ) (hk : k ^ 2 = 1) (p : M) :
    (inner ℂ ((s p).torsionBracket k (lambdaType Ω hΩ k ∘ (chartAt E p).symm)
      (center p)) ((s p).a (center p))).re =
      torsionPair s (hermitianVolume Ω hΩ) k p := by
  rw [torsionBracket_pair, torsionPair_complex _ _ k hk]
  simp only [Function.comp_apply, (chartAt E p).left_inv (mem_chart_source _ _),
    lambdaType_eq Ω hΩ k hk]
  rfl

theorem torsionOperator_pair (p : M) :
    (inner ℂ (torsionOperator Ω hΩ s p) ((s p).a (center p))).re =
      torsionPair s (hermitianVolume Ω hΩ) (-1) p -
        torsionPair s (hermitianVolume Ω hΩ) 1 p := by
  rw [torsionOperator, inner_sub_left, sub_re, bracket_pair_eq_lee Ω hΩ s (-1) (by norm_num),
    bracket_pair_eq_lee Ω hΩ s 1 (by norm_num)]

variable (u : ∀ p, GraphGauge (s p)) (h : CompatibleFrames s)

include h u in
/-- Proposition 3.14 with the two graded commutators acting on the
section. The measure is induced by Ω^n. -/
theorem integrated_commutator :
    (∫ p, (u p).gauge.defectNorm ∂wedgeVolume Ω hΩ) =
      (∫ p, (s p).primeNorm ∂wedgeVolume Ω hΩ) +
      (1/2 : ℝ) * (∫ p, (s p).total ∂wedgeVolume Ω hΩ) +
      ∫ p, (inner ℂ (torsionOperator Ω hΩ s p) ((s p).a (center p))).re ∂wedgeVolume Ω hΩ := by
  simp_rw [torsionOperator_pair]
  exact integrated_of_gluing Ω hΩ u h

end Metric

end Frame
end NonlinearBKNMorphism.ChernLu
