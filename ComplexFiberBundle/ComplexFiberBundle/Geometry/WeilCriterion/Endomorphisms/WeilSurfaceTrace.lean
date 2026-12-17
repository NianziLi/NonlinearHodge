import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilLineLogarithms
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Degree on an oriented surface nerve

The complex below uses every ordered tuple with nonempty intersection.
Empty edges are harmless because their coefficients never occur in the
differential. The geometric inputs are a cycle pairing nontrivially with a
closed cochain and an upper bound on the second Betti number of the nerve.
-/

noncomputable section

open TopologicalSpace

namespace NonlinearHodge.PaperGeometry.Weil

variable {ι S : Type*} [TopologicalSpace S]

/-- An ordered triple with nonempty intersection. -/
def Triple (O : ι → Opens S) :=
  {p : ι × ι × ι // ∃ s, s ∈ O p.1 ∧ s ∈ O p.2.1 ∧ s ∈ O p.2.2}

def triple (O : ι → Opens S) (i j k : ι) (s : S)
    (hi : s ∈ O i) (hj : s ∈ O j) (hk : s ∈ O k) : Triple O :=
  ⟨(i, j, k), s, hi, hj, hk⟩

namespace Triple

variable {O : ι → Opens S}

def i (t : Triple O) : ι := t.val.1
def j (t : Triple O) : ι := t.val.2.1
def k (t : Triple O) : ι := t.val.2.2

def point (t : Triple O) : S := t.property.choose

theorem mem (t : Triple O) :
    t.point ∈ O t.i ∧ t.point ∈ O t.j ∧ t.point ∈ O t.k :=
  t.property.choose_spec

instance [Fintype ι] : Fintype (Triple O) := by
  classical
  unfold Triple
  infer_instance

end Triple

namespace SurfaceTrace

variable (O : ι → Opens S)

/-- The closed constant-coefficient 2-cochains on the nerve. -/
def cocycles : Submodule ℂ (Triple O → ℂ) where
  carrier := {z | ∀ i j k l s hi hj hk hl,
    z (triple O j k l s hj hk hl) - z (triple O i k l s hi hk hl) +
      z (triple O i j l s hi hj hl) - z (triple O i j k s hi hj hk) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i j k l s hi hj hk hl
    simp only [Pi.add_apply]
    linear_combination hx i j k l s hi hj hk hl + hy i j k l s hi hj hk hl
  smul_mem' := by
    intro c x hx i j k l s hi hj hk hl
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * hx i j k l s hi hj hk hl

/-- The Čech differential into closed 2-cochains. -/
def boundary : (ι → ι → ℂ) →ₗ[ℂ] cocycles O where
  toFun a := ⟨fun t => a t.i t.j + a t.j t.k - a t.i t.k, by
    intro i j k l s hi hj hk hl
    simp only [triple, Triple.i, Triple.j, Triple.k]
    abel⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    funext t
    change (a t.i t.j + b t.i t.j) + (a t.j t.k + b t.j t.k) - (a t.i t.k + b t.i t.k) =
      (a t.i t.j + a t.j t.k - a t.i t.k) + (b t.i t.j + b t.j t.k - b t.i t.k)
    abel
  map_smul' := by
    intro c a
    apply Subtype.ext
    funext t
    change c • a t.i t.j + c • a t.j t.k - c • a t.i t.k =
      c • (a t.i t.j + a t.j t.k - a t.i t.k)
    rw [smul_sub, smul_add]

abbrev H2 := (cocycles O) ⧸ LinearMap.range (boundary O)

variable {O} [Fintype ι]

/-- Integration of complex cocycles against an integral chain. -/
def pairing (w : Triple O → ℤ) : cocycles O →ₗ[ℂ] ℂ where
  toFun z := ∑ t, (w t : ℂ) * z.val t
  map_add' := by
    intro x y
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp [Finset.mul_sum, mul_left_comm]

end SurfaceTrace

open SurfaceTrace

/-- Surface data on a finite nerve. The cycle must be homologically
nonzero, since a nonzero chain can itself be a boundary. -/
structure SurfaceTrace (O : ι → Opens S) [Fintype ι] where
  weight : Triple O → ℤ
  cycle : ∀ a, pairing weight (boundary O a) = 0
  nonzero : ∃ z : cocycles O, pairing weight z ≠ 0
  topRank : Module.finrank ℂ (H2 O) ≤ 1

namespace SurfaceTrace

variable {O : ι → Opens S} [Fintype ι] (D : SurfaceTrace O)

/-- The cycle condition lets integration descend to cohomology. -/
def integral : H2 O →ₗ[ℂ] ℂ :=
  (LinearMap.range (boundary O)).liftQ (pairing D.weight) (by
    rintro z ⟨a, rfl⟩
    exact D.cycle a)

theorem integral_mk (z : cocycles O) :
    D.integral (Submodule.Quotient.mk z) = pairing D.weight z := rfl

theorem integral_eq_zero_iff (x : H2 O) : D.integral x = 0 ↔ x = 0 := by
  obtain ⟨v, span⟩ := finrank_le_one_iff.mp D.topRank
  obtain ⟨z, hz⟩ := D.nonzero
  have hv : D.integral v ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := span (Submodule.Quotient.mk z)
    apply hz
    rw [← D.integral_mk, ← hc, map_smul, h, smul_zero]
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := span x
    rw [map_smul, smul_eq_mul] at h
    rw [(mul_eq_zero.mp h).resolve_right hv, zero_smul]
  · rintro rfl
    exact map_zero _

/-- A closed 2-cochain has zero integral exactly when it is exact. -/
theorem trace_eq_zero_iff (z : Triple O → ℂ) (closed : z ∈ cocycles O) :
    (∑ t, (D.weight t : ℂ) * z t) = 0 ↔
      ∃ a : ι → ι → ℂ, ∀ t : Triple O, z t = a t.i t.j + a t.j t.k - a t.i t.k := by
  let x : cocycles O := ⟨z, closed⟩
  change D.integral (Submodule.Quotient.mk x) = 0 ↔ _
  rw [D.integral_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, fun t => congrFun (congrArg Subtype.val ha.symm) t⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, Subtype.ext (funext fun t => (ha t).symm)⟩

def degree (z : Triple O → ℤ) : ℤ := ∑ t, D.weight t * z t

/-- Vanishing of the integral degree tests exactness after change of
coefficients to the complex numbers. -/
theorem degree_eq_zero_iff (z : Triple O → ℤ)
    (closed : ∀ i j k l s hi hj hk hl,
      z (triple O j k l s hj hk hl) - z (triple O i k l s hi hk hl) +
        z (triple O i j l s hi hj hl) - z (triple O i j k s hi hj hk) = 0) :
    D.degree z = 0 ↔
      ∃ a : ι → ι → ℂ, ∀ t : Triple O, (z t : ℂ) = a t.i t.j + a t.j t.k - a t.i t.k := by
  have hc : (fun t => (z t : ℂ)) ∈ cocycles O := by
    intro i j k l s hi hj hk hl
    dsimp only
    exact_mod_cast closed i j k l s hi hj hk hl
  rw [← D.trace_eq_zero_iff _ hc]
  unfold degree
  norm_cast

/-- The surface sum is unchanged by a coboundary, even when the
correcting cochain is only given with complex coefficients. -/
theorem degree_congr (z w : Triple O → ℤ) (a : ι → ι → ℂ)
    (ha : ∀ t : Triple O, (z t : ℂ) - (w t : ℂ) = a t.i t.j + a t.j t.k - a t.i t.k) :
    D.degree z = D.degree w := by
  have h : (∑ t, (D.weight t : ℂ) * ((z t : ℂ) - (w t : ℂ))) = 0 := by
    simp_rw [ha]
    exact D.cycle a
  simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h
  unfold degree
  exact_mod_cast h

end SurfaceTrace

namespace LineTransitionLogs

variable {O : ι → Opens S} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E S] (A : LineTransitionLogs (E := E) O)

def chernOnTriple (t : Triple O) : ℤ := A.chernCocycle t.i t.j t.k t.point

variable (conn : ∀ i j k, IsPreconnected ((O i : Set S) ∩ (O j : Set S) ∩ (O k : Set S)))

include conn in
theorem chernOnTriple_eq (i j k : ι) (s : S)
    (hi : s ∈ O i) (hj : s ∈ O j) (hk : s ∈ O k) :
    A.chernOnTriple (triple O i j k s hi hj hk) = A.chernCocycle i j k s := by
  let t := triple O i j k s hi hj hk
  exact (conn i j k).constant (A.continuousOn_chernCocycle i j k)
    ⟨⟨t.mem.1, t.mem.2.1⟩, t.mem.2.2⟩ ⟨⟨hi, hj⟩, hk⟩

/-- On a cover with connected nonempty triple overlaps, the actual
integer Čech cocycle can be tested by the surface pairing. -/
theorem degree_eq_zero_iff [Fintype ι] (D : SurfaceTrace O)
    (conn : ∀ i j k, IsPreconnected ((O i : Set S) ∩ (O j : Set S) ∩ (O k : Set S))) :
    D.degree A.chernOnTriple = 0 ↔
      ∃ a : ι → ι → ℂ, ∀ i j k s, s ∈ O i → s ∈ O j → s ∈ O k →
        (A.chernCocycle i j k s : ℂ) = a i j + a j k - a i k := by
  refine (D.degree_eq_zero_iff A.chernOnTriple ?_).trans ?_
  · intro i j k l s hi hj hk hl
    simp only [A.chernOnTriple_eq conn]
    exact A.chernCocycle_closed i j k l s hi hj hk hl
  · constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, fun i j k s hi hj hk => ?_⟩
      rw [← A.chernOnTriple_eq conn i j k s hi hj hk]
      exact ha (triple O i j k s hi hj hk)
    · rintro ⟨a, ha⟩
      exact ⟨a, fun t => ha t.i t.j t.k t.point t.mem.1 t.mem.2.1 t.mem.2.2⟩

variable (B : LineTransitionLogs (E := E) O)

/-- The difference between logarithms after a change of local frames,
corrected by the frame logarithms, is constant on each connected overlap. -/
private theorem exists_log_correction
    (pair : ∀ i j, IsPreconnected ((O i : Set S) ∩ (O j : Set S)))
    (f : ι → S → ℂ) (hf : ∀ i, ContinuousOn (f i) (O i))
    (changeFrame : ∀ i j s, s ∈ O i → s ∈ O j →
      Complex.exp (f j s - f i s) * (B.transition i j s : ℂ) = A.transition i j s) :
    ∃ a : ι → ι → ℂ, ∀ i j s, s ∈ O i → s ∈ O j →
      A.log i j s - B.log i j s - (f j s - f i s) = a i j := by
  suffices h : ∀ i j, ∃ c : ℂ, ∀ s, s ∈ O i → s ∈ O j →
        A.log i j s - B.log i j s - (f j s - f i s) = c by
    choose a ha using h
    exact ⟨a, ha⟩
  intro i j
  let U := (O i : Set S) ∩ (O j : Set S)
  by_cases hu : U.Nonempty
  · obtain ⟨x, hx⟩ := hu
    let g : S → Multiplicative ℂ := fun s => Multiplicative.ofAdd
      (A.log i j s - B.log i j s - (f j s - f i s))
    have hc : ContinuousOn g U :=
      ((A.holomorphic i j).continuousOn.sub (B.holomorphic i j).continuousOn).sub
        (((hf j).mono Set.inter_subset_right).sub ((hf i).mono Set.inter_subset_left))
    have he (s : S) (hs : s ∈ U) : complexExponentialCover (g s) = 1 := by
      apply Units.ext
      change Complex.exp (A.log i j s - B.log i j s - (f j s - f i s)) = 1
      rw [Complex.exp_sub, Complex.exp_sub, A.exp_log i j s hs.1 hs.2,
        B.exp_log i j s hs.1 hs.2, ← changeFrame i j s hs.1 hs.2,
        mul_div_cancel_right₀ _ (B.transition i j s).ne_zero, div_self (Complex.exp_ne_zero _)]
    refine ⟨Multiplicative.toAdd (g x), fun s hi hj => ?_⟩
    exact congrArg Multiplicative.toAdd (complexExponentialCover_covering.constOn_of_comp
      (pair i j) hc (fun y hy z hz => (he y hy).trans (he z hz).symm) ⟨hi, hj⟩ hx)
  · exact ⟨0, fun s hi hj => (hu ⟨s, hi, hj⟩).elim⟩

/-- Independence of the choice of local frame when the frame changes
have continuous logarithms on the patches. -/
theorem degree_changeFrame [Fintype ι] (D : SurfaceTrace O)
    (pair : ∀ i j, IsPreconnected ((O i : Set S) ∩ (O j : Set S)))
    (f : ι → S → ℂ) (hf : ∀ i, ContinuousOn (f i) (O i))
    (changeFrame : ∀ i j s, s ∈ O i → s ∈ O j →
      Complex.exp (f j s - f i s) * (B.transition i j s : ℂ) = A.transition i j s) :
    D.degree A.chernOnTriple = D.degree B.chernOnTriple := by
  obtain ⟨a, ha⟩ := A.exists_log_correction B pair f hf changeFrame
  apply D.degree_congr _ _ (fun i j => a i j / period)
  intro t
  obtain ⟨hi, hj, hk⟩ := t.mem
  simp only [chernOnTriple, ← add_div, ← sub_div]
  rw [eq_div_iff period_ne_zero, sub_mul, A.period_mul_chernCocycle _ _ _ _ hi hj hk,
    B.period_mul_chernCocycle _ _ _ _ hi hj hk,
    ← ha _ _ _ hi hj, ← ha _ _ _ hj hk, ← ha _ _ _ hi hk]
  abel

/-- In particular the degree does not depend on the branches chosen
for the transition logarithms. -/
theorem degree_changeLog [Fintype ι] (D : SurfaceTrace O)
    (pair : ∀ i j, IsPreconnected ((O i : Set S) ∩ (O j : Set S)))
    (agree : ∀ i j s, s ∈ O i → s ∈ O j → A.transition i j s = B.transition i j s) :
    D.degree A.chernOnTriple = D.degree B.chernOnTriple := by
  apply A.degree_changeFrame B D pair (fun _ _ => 0) (fun _ => continuousOn_const)
  intro i j s hi hj
  simp [agree i j s hi hj]

end LineTransitionLogs

end NonlinearHodge.PaperGeometry.Weil
