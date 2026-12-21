import NonlinearBKNMorphism.Algebra.LieTheory.SemisimpleAdjointCovering
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, arXiv 2602.13838v3,
Associated bundles, Definition 2.34, around source line 1051.

This is the polar deformation step for a prescribed compact real form.
SemisimpleAdjointCovering supplies the bracket and the classification of
derivations. The Killing form is the trace of the product of adjoint
operators. The Hermitian pairing is linear in its first argument.

Real powers are constructed on orthonormal eigenbases. Compactness of
the frame space proves joint continuity at repeated eigenvalues as well.
Smooth ambient charts and velocities of real curves describe the embedded
real Lie subgroup and its Lie algebra.
-/

noncomputable section

open Set Filter
open NonlinearHodge.PaperGeometry
open NzLean.Algebra.SemisimpleAdjointCovering
open scoped Manifold Topology ContDiff ComplexConjugate

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.Algebra.CompactFormPolarRetraction

abbrev Index (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  Fin (Module.finrank ℂ V)

/-- A positive definite Hermitian pairing linear in its first argument. -/
structure Herm (V : Type*) [AddCommGroup V] [Module ℂ V] where
  pair : V → V → ℂ
  add : ∀ x y z, pair (x + y) z = pair x z + pair y z
  smul : ∀ (c : ℂ) x y, pair (c • x) y = c * pair x y
  symm : ∀ x y, conj (pair x y) = pair y x
  pos : ∀ x, x ≠ 0 → 0 < (pair x x).re

section Algebraic

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

abbrev Frame (H : Herm V) :=
  {b : Index V → V // ∀ i j, H.pair (b i) (b j) = if i = j then 1 else 0}

namespace Herm

variable (H : Herm V)

def lin (y : V) : V →ₗ[ℂ] ℂ where
  toFun x := H.pair x y
  map_add' x z := H.add x z y
  map_smul' c x := H.smul c x y

theorem lin_apply (x y : V) : H.lin y x = H.pair x y := rfl

theorem zero_left (y : V) : H.pair 0 y = 0 := map_zero (H.lin y)

theorem sub_left (x y z : V) : H.pair (x - y) z = H.pair x z - H.pair y z :=
  map_sub (H.lin z) x y

theorem add_right (x y z : V) :
    H.pair x (y + z) = H.pair x y + H.pair x z := by
  rw [← H.symm (y + z) x, H.add, map_add, H.symm, H.symm]

theorem sub_right (x y z : V) :
    H.pair x (y - z) = H.pair x y - H.pair x z := by
  rw [← H.symm (y - z) x, H.sub_left, map_sub, H.symm, H.symm]

theorem smul_right (c : ℂ) (x y : V) :
    H.pair x (c • y) = conj c * H.pair x y := by
  rw [← H.symm (c • y) x, H.smul, map_mul, H.symm]

theorem nonneg (x : V) : 0 ≤ (H.pair x x).re := by
  by_cases h : x = 0
  · subst x
    simp [H.zero_left]
  · exact (H.pos x h).le

theorem diag_ne {x : V} (hx : x ≠ 0) : H.pair x x ≠ 0 := by
  intro he
  have hp := H.pos x hx
  rw [he, Complex.zero_re] at hp
  exact (lt_irrefl (0 : ℝ)) hp

theorem ext_left {x y : V} (e : ∀ z, H.pair x z = H.pair y z) : x = y := by
  by_contra h
  apply H.diag_ne (sub_ne_zero.mpr h)
  rw [H.sub_left, e (x - y), sub_self]

theorem ext_right {x y : V} (e : ∀ z, H.pair z x = H.pair z y) : x = y := by
  apply H.ext_left
  intro z
  rw [← H.symm z x, ← H.symm z y, e z]

private theorem real_of_fixed {z : ℂ} (hz : conj z = z) : (z.re : ℂ) = z := by
  apply Complex.ext
  · rfl
  · have h := congrArg Complex.im hz
    rw [Complex.conj_im] at h
    rw [Complex.ofReal_im]
    linarith

theorem frame_unit (b : Frame H) (i : Index V) : H.pair (b.val i) (b.val i) = 1 := by
  simp [b.property]

theorem frame_orth (b : Frame H) {i j : Index V} (h : i ≠ j) :
    H.pair (b.val i) (b.val j) = 0 := by
  simp [b.property, h]

theorem frame_ne (b : Frame H) (i : Index V) : b.val i ≠ 0 := by
  intro hz
  have e := H.frame_unit b i
  rw [hz, H.zero_left] at e
  exact zero_ne_one e

/-- The pairing with the ith frame vector recovers the ith coefficient. -/
theorem coeff_sum (b : Frame H) (c : Index V → ℂ) (i : Index V) :
    H.pair (∑ j, c j • b.val j) (b.val i) = c i := by
  change H.lin (b.val i) (∑ j, c j • b.val j) = c i
  rw [map_sum]
  change (∑ j, H.pair (c j • b.val j) (b.val i)) = c i
  rw [Finset.sum_eq_single i]
  · rw [H.smul, H.frame_unit, mul_one]
  · intro j _ hji
    rw [H.smul, H.frame_orth b hji, mul_zero]
  · simp

/-- Positivity bounds the pairing of two unit vectors. -/
theorem coefficient_bound (x y : V) (hx : H.pair x x = 1) (hy : H.pair y y = 1) :
    ‖H.pair x y‖ ≤ 1 := by
  let z := x - H.pair x y • y
  have hz : H.pair z y = 0 := by
    unfold z
    rw [H.sub_left, H.smul, hy, mul_one, sub_self]
  have e : H.pair z z = 1 - H.pair x y * conj (H.pair x y) := by
    change H.pair z (x - H.pair x y • y) = _
    rw [H.sub_right, H.smul_right, hz, mul_zero, sub_zero]
    change H.pair (x - H.pair x y • y) x = _
    rw [H.sub_left, hx, H.smul, H.symm x y]
  have hp := H.nonneg z
  rw [e, Complex.sub_re, Complex.one_re, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hp
  nlinarith [sq_nonneg (‖H.pair x y‖ - 1)]

variable [FiniteDimensional ℂ V]

/-- Find a unit eigenvector in the invariant orthogonal complement of
an existing family of eigenvectors. -/
private theorem further_eigenvector (T : V →ₗ[ℂ] V)
    (hs : ∀ x y, H.pair (T x) y = H.pair x (T y))
    {n : ℕ} (b : Fin n → V) (r : Fin n → ℝ)
    (he : ∀ i, T (b i) = (r i : ℂ) • b i)
    (hn : n < Module.finrank ℂ V) :
    ∃ v : V, ∃ s : ℝ, H.pair v v = 1 ∧
      (∀ i, H.pair v (b i) = 0) ∧ T v = (s : ℂ) • v := by
  classical
  let f : V →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi fun i => H.lin (b i)
  let W : Submodule ℂ V := LinearMap.ker f
  have hW : W ≠ ⊥ := by
    intro h
    have hk : LinearMap.ker f = ⊥ := h
    have hr := LinearMap.finrank_range_add_finrank_ker f
    rw [hk] at hr
    have hr' : Module.finrank ℂ (LinearMap.range f) = Module.finrank ℂ V := by
      simpa using hr
    have hle : Module.finrank ℂ (LinearMap.range f) ≤ n := by
      simpa using (LinearMap.range f).finrank_le
    rw [hr'] at hle
    exact hn.not_ge hle
  have hw : ∃ w : V, w ∈ W ∧ w ≠ 0 := by
    by_contra h
    apply hW
    apply bot_unique
    intro w hw
    change w = 0
    by_contra hw0
    exact h ⟨w,hw,hw0⟩
  obtain ⟨w,hw,hw0⟩ := hw
  letI : Nontrivial W := ⟨⟨⟨w,hw⟩,0,fun e =>
    hw0 (congrArg (fun v : W => v.val) e)⟩⟩
  have stable (x : V) (hx : x ∈ W) : T x ∈ W := by
    change f x = 0 at hx
    change f (T x) = 0
    funext i
    change H.pair (T x) (b i) = 0
    have hx' : H.pair x (b i) = 0 := congrFun hx i
    rw [hs, he i, H.smul_right, hx', mul_zero]
  let S : Module.End ℂ W := {
    toFun := fun x => ⟨T x.val,stable x.val x.property⟩
    map_add' := fun x y => Subtype.ext (T.map_add x.val y.val)
    map_smul' := fun a x => Subtype.ext (T.map_smul a x.val) }
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue S
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  have ev : T v.val = c • v.val :=
    congrArg (fun x : W => x.val) hv.apply_eq_smul
  have nv : v.val ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have rc : conj c = c := by
    have e := hs v.val v.val
    rw [ev, H.smul, H.smul_right] at e
    exact mul_right_cancel₀ (H.diag_ne nv) e.symm
  let d := Real.sqrt (H.pair v.val v.val).re
  have pd : 0 < d := Real.sqrt_pos.mpr (H.pos v.val nv)
  have nd : (d : ℂ) ≠ 0 := by
    intro h
    exact pd.ne' (Complex.ofReal_injective (h.trans Complex.ofReal_zero.symm))
  have sd : (d : ℂ) * (d : ℂ) = H.pair v.val v.val := by
    rw [← Complex.ofReal_mul, ← pow_two,
      show d ^ 2 = (H.pair v.val v.val).re from Real.sq_sqrt (H.nonneg v.val)]
    exact real_of_fixed (H.symm v.val v.val)
  refine ⟨(d : ℂ)⁻¹ • v.val,c.re,?_,?_,?_⟩
  · rw [H.smul, H.smul_right, map_inv₀, Complex.conj_ofReal, ← sd,
      ← mul_assoc ((d : ℂ)⁻¹) (d : ℂ) (d : ℂ), inv_mul_cancel₀ nd,
      one_mul, inv_mul_cancel₀ nd]
  · intro i
    have hmem : f v.val = 0 := v.property
    have e : H.pair v.val (b i) = 0 := congrFun hmem i
    rw [H.smul, e, mul_zero]
  · rw [map_smul, ev, real_of_fixed rc]
    exact smul_comm _ _ _

/-- The finite-dimensional spectral theorem for the specified pairing. -/
theorem diagonalize (T : V →ₗ[ℂ] V)
    (hs : ∀ x y, H.pair (T x) y = H.pair x (T y)) :
    ∃ b : Frame H, ∃ r : Index V → ℝ,
      ∀ i, T (b.val i) = (r i : ℂ) • b.val i := by
  classical
  have build (n : ℕ) (hn : n ≤ Module.finrank ℂ V) :
      ∃ b : Fin n → V, ∃ r : Fin n → ℝ,
        (∀ i j, H.pair (b i) (b j) = if i = j then 1 else 0) ∧
        ∀ i, T (b i) = (r i : ℂ) • b i := by
    induction n with
    | zero =>
      exact ⟨fun _ => 0,fun _ => 0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨b,r,hb,he⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨v,s,hv,ho,ev⟩ := H.further_eigenvector T hs b r he hn
      let b' : Fin (n + 1) → V := Fin.cons v b
      let r' : Fin (n + 1) → ℝ := Fin.cons s r
      refine ⟨b',r',?_,?_⟩
      · intro i j
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => simpa [b'] using hv
          | succ j =>
            have hne : (0 : Fin (n + 1)) ≠ j.succ := by
              intro e
              have bad : (0 : ℕ) = Nat.succ j.val := congrArg Fin.val e
              cases bad
            simpa [b', hne] using ho j
        | succ i =>
          cases j using Fin.cases with
          | zero =>
            have e : H.pair (b i) v = 0 := by
              rw [← H.symm v (b i), ho i, map_zero]
            simpa [b'] using e
          | succ j => simpa [b'] using hb i j
      · intro i
        cases i using Fin.cases with
        | zero => simpa [b',r'] using ev
        | succ i => simpa [b',r'] using he i
  obtain ⟨b,r,hb,he⟩ := build (Module.finrank ℂ V) le_rfl
  exact ⟨⟨b,hb⟩,r,he⟩

def standard : Frame H :=
  (H.diagonalize (LinearMap.id : V →ₗ[ℂ] V) (fun _ _ => rfl)).choose

theorem test (b : Frame H) {x y : V}
    (e : ∀ i, H.pair x (b.val i) = H.pair y (b.val i)) : x = y := by
  let f : V →ₗ[ℂ] (Index V → ℂ) := LinearMap.pi fun i => H.lin (b.val i)
  have surj : Function.Surjective f := by
    intro c
    refine ⟨∑ j, c j • b.val j,?_⟩
    funext i
    exact H.coeff_sum b c i
  have rank : Module.finrank ℂ V = Module.finrank ℂ (Index V → ℂ) := by
    simp [Index]
  have inj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mpr surj
  apply inj
  funext i
  exact e i

theorem expand (b : Frame H) (x : V) :
    x = ∑ i, H.pair x (b.val i) • b.val i := by
  apply H.test b
  intro i
  exact (H.coeff_sum b (fun j => H.pair x (b.val j)) i).symm

end Herm
end Algebraic

end NzLean.Algebra.CompactFormPolarRetraction
end
