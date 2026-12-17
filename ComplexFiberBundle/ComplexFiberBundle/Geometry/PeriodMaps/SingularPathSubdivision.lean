import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FunProp

/-!
Auxiliary singular-chain calculation for the integral comparison in the
rank-one argument of Li–Sheng, Nonlinear harmonic bundles, Theorem 6.32.
We identify the one-simplex with the unit interval by its second coordinate.
The three ordered faces insert a zero into the coordinates (1-u,u).
-/

namespace ComplexFiberBundle.Geometry.PeriodMaps.SingularPath

noncomputable section

open scoped unitInterval BigOperators

universe u

/-- The closed two-simplex in barycentric coordinates. -/
abbrev Triangle :=
  {s : ℝ × ℝ × ℝ // 0 ≤ s.1 ∧ 0 ≤ s.2.1 ∧ 0 ≤ s.2.2 ∧
    s.1 + s.2.1 + s.2.2 = 1}

def face0 : C(I, Triangle) where
  toFun t := ⟨(0, 1 - t.val, t.val), le_rfl, sub_nonneg.mpr t.property.2,
    t.property.1, by
      change (0 : ℝ) + (1 - t.val) + t.val = 1
      rw [zero_add, sub_add_cancel]⟩
  continuous_toFun := by fun_prop

def face1 : C(I, Triangle) where
  toFun t := ⟨(1 - t.val, 0, t.val), sub_nonneg.mpr t.property.2,
    le_rfl, t.property.1, by
      change (1 - t.val) + 0 + t.val = 1
      rw [add_zero, sub_add_cancel]⟩
  continuous_toFun := by fun_prop

def face2 : C(I, Triangle) where
  toFun t := ⟨(1 - t.val, t.val, 0), sub_nonneg.mpr t.property.2,
    t.property.1, le_rfl, by
      change (1 - t.val) + t.val + 0 = 1
      rw [add_zero, sub_add_cancel]⟩
  continuous_toFun := by fun_prop

/-- The affine parameter on the simplex with vertex values a, b, c. -/
def triangleTime (a b c : I) : C(Triangle, I) where
  toFun s := ⟨s.val.1 * a.val + s.val.2.1 * b.val + s.val.2.2 * c.val, by
    obtain ⟨h0, h1, h2, hs⟩ := s.property
    refine ⟨add_nonneg (add_nonneg (mul_nonneg h0 a.property.1)
      (mul_nonneg h1 b.property.1)) (mul_nonneg h2 c.property.1), ?_⟩
    calc
      _ ≤ s.val.1 * 1 + s.val.2.1 * 1 + s.val.2.2 * 1 :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left a.property.2 h0)
          (mul_le_mul_of_nonneg_left b.property.2 h1))
          (mul_le_mul_of_nonneg_left c.property.2 h2)
      _ = 1 := by simpa only [mul_one] using hs⟩
  continuous_toFun := by fun_prop

/-- Affine interpolation, with no ordering restriction on the endpoints. -/
def affineTime (a b : I) : C(I, I) where
  toFun t := ⟨(1 - t.val) * a.val + t.val * b.val, by
    have h := (triangleTime a b b (face2 t)).property
    change (1 - t.val) * a.val + t.val * b.val + 0 * b.val ∈ I at h
    simpa only [zero_mul, add_zero] using h⟩
  continuous_toFun := by fun_prop

abbrev OneChain (X : Type u) [TopologicalSpace X] :=
  FreeAbelianGroup C(I, X)

abbrev TwoChain (X : Type u) [TopologicalSpace X] :=
  FreeAbelianGroup C(Triangle, X)

/-- The integral singular boundary in degree two, in vertex order. -/
def boundaryTwo (X : Type u) [TopologicalSpace X] : TwoChain X →+ OneChain X :=
  FreeAbelianGroup.lift fun S : C(Triangle, X) =>
    FreeAbelianGroup.of (S.comp face0) - FreeAbelianGroup.of (S.comp face1) +
      FreeAbelianGroup.of (S.comp face2)

/-- All singular one-chains modulo boundaries of singular two-chains. -/
abbrev PathQuotient (X : Type u) [TopologicalSpace X] :=
  OneChain X ⧸ (boundaryTwo X).range

variable {X : Type u} [TopologicalSpace X]

def pathClass (p : C(I, X)) : PathQuotient X :=
  QuotientAddGroup.mk' (boundaryTwo X).range (FreeAbelianGroup.of p)

def subpath (p : C(I, X)) (a b : I) : C(I, X) :=
  p.comp (affineTime a b)

/-- The alternating boundary of every singular triangle vanishes in the quotient. -/
theorem faceRelation (S : C(Triangle, X)) :
    pathClass (S.comp face1) =
      pathClass (S.comp face2) + pathClass (S.comp face0) := by
  have h : pathClass (S.comp face0) - pathClass (S.comp face1) +
      pathClass (S.comp face2) = 0 := by
    unfold pathClass
    rw [← map_sub, ← map_add, ← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
    refine ⟨FreeAbelianGroup.of S, ?_⟩
    rw [boundaryTwo, FreeAbelianGroup.lift_apply_of]
  rw [add_comm, ← add_sub_assoc, sub_eq_zero] at h
  exact h.symm

/-- Restrict the simplex with parameter values a, b, c to its three faces. -/
theorem subpath_add (p : C(I, X)) (a b c : I) :
    pathClass (subpath p a c) =
      pathClass (subpath p a b) + pathClass (subpath p b c) := by
  let tri : C(Triangle, X) := p.comp (triangleTime a b c)
  have edge (f : C(I, Triangle)) (x y : I)
      (e : ∀ t : I, (triangleTime a b c (f t)).val =
        (1 - t.val) * x.val + t.val * y.val) :
      tri.comp f = subpath p x y := by
    apply ContinuousMap.ext
    intro t
    change p (triangleTime a b c (f t)) = p (affineTime x y t)
    apply congrArg p
    apply Subtype.ext
    exact e t
  have e0 := edge face0 b c (fun t => by
    change 0 * a.val + (1 - t.val) * b.val + t.val * c.val =
      (1 - t.val) * b.val + t.val * c.val
    rw [zero_mul, zero_add])
  have e1 := edge face1 a c (fun t => by
    change (1 - t.val) * a.val + 0 * b.val + t.val * c.val =
      (1 - t.val) * a.val + t.val * c.val
    rw [zero_mul, add_zero])
  have e2 := edge face2 a b (fun t => by
    change (1 - t.val) * a.val + t.val * b.val + 0 * c.val =
      (1 - t.val) * a.val + t.val * b.val
    rw [zero_mul, add_zero])
  simpa only [e0, e1, e2] using faceRelation tri

/-- The completely degenerate triangle gives the empty subdivision identity. -/
theorem subpath_self (p : C(I, X)) (a : I) :
    pathClass (subpath p a a) = 0 := by
  have h := (subpath_add p a a a).symm
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem pathClass_const (x : X) :
    pathClass (ContinuousMap.const I x) = 0 :=
  subpath_self (ContinuousMap.const I x) 0

theorem subpath_zero_one (p : C(I, X)) : subpath p 0 1 = p := by
  apply ContinuousMap.ext
  intro t
  change p (affineTime 0 1 t) = p t
  apply congrArg p
  apply Subtype.ext
  change (1 - t.val) * 0 + t.val * 1 = t.val
  rw [mul_zero, zero_add, mul_one]

/-- Reversing an oriented subpath negates its class. -/
theorem subpath_reverse (p : C(I, X)) (a b : I) :
    pathClass (subpath p b a) = -pathClass (subpath p a b) := by
  have h := (subpath_add p a b a).symm.trans (subpath_self p a)
  exact add_left_cancel (h.trans (add_neg_cancel _).symm)

/-- Finite subdivision in the singular chain quotient. The sequence may repeat
vertices or reverse direction, and the sum is empty when m is zero. -/
theorem subdivision (p : C(I, X)) (m : ℕ) (t : Fin (m + 1) → I) :
    pathClass (subpath p (t 0) (t (Fin.last m))) =
      ∑ i : Fin m, pathClass (subpath p (t i.castSucc) (t i.succ)) := by
  induction m with
  | zero =>
    change pathClass (subpath p (t 0) (t 0)) = _
    simp [subpath_self]
  | succ m ih =>
    let tail : Fin (m + 1) → I := fun i => t i.succ
    rw [Fin.sum_univ_succ]
    refine (subpath_add p (t 0) (tail 0) (tail (Fin.last m))).trans ?_
    exact congrArg (fun z => pathClass (subpath p (t 0) (tail 0)) + z) (ih tail)

end

end ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
