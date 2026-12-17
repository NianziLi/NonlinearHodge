import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
Source. Nonlinear harmonic bundles, proof of Theorem 6.32, rank-one case,
near line 2851. This module proves the polarization and period quotient
step of that proof.

We use an atlas presentation of a weight-one integral variation. The rank
of F is k, and the rank of the integral local system is k + k. Pointwise
bases label the fibers globally, without any continuity requirement on
those labels. The actual local trivializations are recorded separately.
The four blocks j, p, r, t describe an adapted frame of the filtration.
The splittings r and t may change between charts.

The convention for the polarization is q v u = Q(u,v). Holomorphicity
in the atlas means complex Frechet differentiability at every point of
the corresponding open coordinate domain.
-/

noncomputable section

open Set Filter
open scoped Topology ComplexConjugate BigOperators

namespace NzLean.VariationNonabelianHodgeStructure
namespace PeriodCharts

abbrev D (k : ℕ) := Fin k → ℂ
abbrev H (k : ℕ) := Fin (k + k) → ℂ
abbrev RVec (k : ℕ) := Fin (k + k) → ℝ
abbrev ZVec (k : ℕ) := Fin (k + k) → ℤ
abbrev Cov (k : ℕ) := D k →L[ℂ] ℂ

def conjugate {k : ℕ} (v : H k) : H k := fun i => conj (v i)

def realIn (k : ℕ) : RVec k →ₗ[ℝ] H k where
  toFun x i := Complex.ofRealCLM (x i)
  map_add' x y := funext fun i => map_add Complex.ofRealCLM (x i) (y i)
  map_smul' a x := funext fun i => map_smul Complex.ofRealCLM a (x i)

def realCLM (k : ℕ) : RVec k →L[ℝ] H k :=
  (realIn k).toContinuousLinearMap

def integerReal (k : ℕ) : ZVec k →+ RVec k where
  toFun m i := (m i : ℝ)
  map_zero' := by
    funext i
    simp
  map_add' m n := by
    funext i
    simp

def integerIn (k : ℕ) : ZVec k →+ H k :=
  (realIn k).toAddMonoidHom.comp (integerReal k)

theorem conjugate_zero (k : ℕ) : conjugate (0 : H k) = 0 := by
  funext i
  simp [conjugate]

theorem conjugate_real {k : ℕ} (x : RVec k) :
    conjugate (realIn k x) = realIn k x := by
  funext i
  change conj ((x i : ℝ) : ℂ) = ((x i : ℝ) : ℂ)
  simp

theorem real_trace {k : ℕ} (v : H k) :
    realIn k (fun i => (v i).re + (v i).re) = v + conjugate v := by
  funext i
  change (((v i).re + (v i).re : ℝ) : ℂ) = v i + conj (v i)
  apply Complex.ext <;> simp [two_mul]

theorem realIn_injective (k : ℕ) : Function.Injective (realIn k) := by
  intro x y h
  funext i
  have hi := congrFun h i
  change (x i : ℂ) = (y i : ℂ) at hi
  simpa using congrArg Complex.re hi

theorem integer_norm {k : ℕ} (m : ZVec k) (hm : m ≠ 0) :
    1 ≤ ‖integerReal k m‖ := by
  have hex : ∃ i, m i ≠ 0 := by
    by_contra h
    apply hm
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  have hp : 0 < |m i| := abs_pos.mpr hi
  have h1 : (1 : ℤ) ≤ |m i| := by omega
  have hr : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast h1
  refine le_trans ?_ (norm_le_pi_norm (integerReal k m) i)
  change 1 ≤ ‖(m i : ℝ)‖
  rwa [Real.norm_eq_abs]

/-- The coordinate vectors of the marked integral local system. -/
def intAxis (k : ℕ) (i : Fin (k + k)) : ZVec k :=
  fun j => if i = j then 1 else 0

theorem int_expand {k : ℕ} (m : ZVec k) :
    (∑ i : Fin (k + k), m i • intAxis k i) = m := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · change m j • intAxis k j j = m j
    simp [intAxis, zsmul_eq_mul]
  · intro i _ hij
    change m i • intAxis k i j = 0
    simp [intAxis, hij]
  · simp

theorem real_expand {k : ℕ} (x : RVec k) :
    (∑ i : Fin (k + k), x i • integerReal k (intAxis k i)) = x := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · change x j • ((intAxis k j j : ℤ) : ℝ) = x j
    simp [intAxis, smul_eq_mul]
  · intro i _ hij
    change x i • ((intAxis k i j : ℤ) : ℝ) = 0
    simp [intAxis, hij]
  · simp

/-- Extend an integral change of marking by real linear combinations
of its columns. -/
def extendZ {k : ℕ} (e : ZVec k ≃ₗ[ℤ] ZVec k) : RVec k →ₗ[ℝ] RVec k where
  toFun x := ∑ i : Fin (k + k), x i • integerReal k (e (intAxis k i))
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_eq_mul, mul_smul]

theorem extendZ_integer {k : ℕ} (e : ZVec k ≃ₗ[ℤ] ZVec k) (m : ZVec k) :
    extendZ e (integerReal k m) = integerReal k (e m) := by
  have h := congrArg (fun v : ZVec k => integerReal k (e v)) (int_expand m)
  simp only [map_sum, map_zsmul] at h
  change (∑ i : Fin (k + k), (m i : ℝ) • integerReal k (e (intAxis k i))) =
    integerReal k (e m)
  simpa only [Int.cast_smul_eq_zsmul] using h

theorem extendZ_left {k : ℕ} (e : ZVec k ≃ₗ[ℤ] ZVec k) (x : RVec k) :
    extendZ e.symm (extendZ e x) = x := by
  rw [← real_expand x]
  simp only [map_sum, map_smul, extendZ_integer, LinearEquiv.symm_apply_apply]

def integralBasis {k : ℕ} (e : ZVec k ≃ₗ[ℤ] ZVec k) : RVec k ≃ₗ[ℝ] RVec k :=
  LinearEquiv.ofBijective (extendZ e) (by
    constructor
    · intro x y h
      have hh := congrArg (extendZ e.symm) h
      rw [extendZ_left, extendZ_left] at hh
      exact hh
    · intro x
      exact ⟨extendZ e.symm x, extendZ_left e.symm x⟩)

theorem integralBasis_apply {k : ℕ} (e : ZVec k ≃ₗ[ℤ] ZVec k) (m : ZVec k) :
    integralBasis e (integerReal k m) = integerReal k (e m) :=
  extendZ_integer e m

/-- A polarized fiber in integral coordinates and an adapted complex
frame. The equivalence q expresses nondegeneracy on the entire V.
The Hodge decomposition and the Riemann bilinear relations are given
in the integral coordinates. -/
structure HodgeFiber (k : ℕ) where
  j : D k →L[ℂ] H k
  p : H k →L[ℂ] D k
  r : H k →L[ℂ] D k
  t : D k →L[ℂ] H k
  q : H k ≃L[ℂ] (H k →L[ℂ] ℂ)
  pj : ∀ u, p (j u) = 0
  rj : ∀ u, r (j u) = u
  pt : ∀ b, p (t b) = b
  decompose : ∀ v, v = j (r v) + t (p v)
  alternating : ∀ v, q v v = 0
  integral : ∀ m n : ZVec k, ∃ z : ℤ, q (integerIn k n) (integerIn k m) = (z : ℂ)
  isotropic : ∀ u w, q (j u) (j w) = 0
  positive : ∀ u, u ≠ 0 → 0 < (Complex.I * q (conjugate (j u)) (j u)).re
  hodge : ∀ v, ∃ u w, v = j u + conjugate (j w)

namespace HodgeFiber

variable {k : ℕ} (a : HodgeFiber k)

theorem kernel (v : H k) : a.p v = 0 ↔ ∃ u, v = a.j u := by
  constructor
  · intro h
    refine ⟨a.r v, ?_⟩
    have e := a.decompose v
    rw [h, map_zero, add_zero] at e
    exact e
  · rintro ⟨u, rfl⟩
    exact a.pj u

theorem positive_zero (u : D k)
    (h : a.q (conjugate (a.j u)) (a.j u) = 0) : u = 0 := by
  by_contra hu
  have hp := a.positive u hu
  simp [h] at hp

/-- The annihilator of F has zero conjugate Hodge component. -/
theorem annihilator (v : H k) (h : ∀ u, a.q v (a.j u) = 0) : a.p v = 0 := by
  obtain ⟨x, y, he⟩ := a.hodge v
  have hz := h y
  rw [he, map_add, add_apply, a.isotropic, zero_add] at hz
  have hy := a.positive_zero y hz
  rw [he, hy, map_zero, conjugate_zero k, add_zero, a.pj]

def forward (b : D k) : Cov k := (a.q (a.t b)).comp a.j

def backward (l : Cov k) : D k := a.p (a.q.symm (l.comp a.r))

theorem forward_p (v : H k) (u : D k) :
    a.forward (a.p v) u = a.q v (a.j u) := by
  have h : a.q v (a.j u) =
      a.q (a.j (a.r v) + a.t (a.p v)) (a.j u) :=
    congrArg (fun w : H k => a.q w (a.j u)) (a.decompose v)
  rw [map_add, add_apply, a.isotropic, zero_add] at h
  exact h.symm

theorem forward_injective : Function.Injective a.forward := by
  intro b c h
  have hz : a.p (a.t b - a.t c) = 0 := by
    apply a.annihilator
    intro u
    rw [map_sub, sub_apply, sub_eq_zero]
    exact congrArg (fun l : Cov k => l u) h
  rw [map_sub, a.pt, a.pt, sub_eq_zero] at hz
  exact hz

theorem forward_backward (l : Cov k) : a.forward (a.backward l) = l := by
  apply ContinuousLinearMap.ext
  intro u
  unfold backward
  rw [a.forward_p, a.q.apply_symm_apply, ContinuousLinearMap.comp_apply, a.rj]

/-- The perfect pairing on V/F. Extending a functional by the adapted
frame gives its inverse, and isotropy makes the pairing independent of
the lift of a quotient vector. -/
def polar : D k ≃ₗ[ℂ] Cov k where
  toFun := a.forward
  invFun := a.backward
  map_add' := by
    intro b c
    apply ContinuousLinearMap.ext
    intro u
    change a.q (a.t (b + c)) (a.j u) =
      a.q (a.t b) (a.j u) + a.q (a.t c) (a.j u)
    rw [map_add, map_add, add_apply]
  map_smul' := by
    intro z b
    apply ContinuousLinearMap.ext
    intro u
    change a.q (a.t (z • b)) (a.j u) = z • a.q (a.t b) (a.j u)
    rw [map_smul, map_smul, smul_apply]
  left_inv b := a.forward_injective (a.forward_backward (a.forward b))
  right_inv := a.forward_backward

theorem polar_p (v : H k) (u : D k) :
    a.polar (a.p v) u = a.q v (a.j u) := a.forward_p v u

def realMap : RVec k →ₗ[ℝ] D k :=
  (a.p.toLinearMap.restrictScalars ℝ).comp (realIn k)

/-- A real vector in F is zero. A lift with conjugate Hodge component
conjugate (j w) has the real representative j w + conjugate (j w). -/
theorem realMap_bijective : Function.Bijective a.realMap := by
  constructor
  · have hz : ∀ x, a.realMap x = 0 → x = 0 := by
      intro x hx
      obtain ⟨u, hu⟩ := (a.kernel (realIn k x)).mp hx
      have hc : conjugate (a.j u) = a.j u := by
        rw [← hu, conjugate_real]
      have he : u = 0 := a.positive_zero u (by rw [hc, a.isotropic])
      apply realIn_injective k
      simpa only [he, map_zero] using hu
    intro x y h
    apply sub_eq_zero.mp
    apply hz
    rw [map_sub, h, sub_self]
  · intro b
    obtain ⟨u, w, he⟩ := a.hodge (a.t b)
    have hp := congrArg a.p he
    rw [a.pt, map_add, a.pj, zero_add] at hp
    refine ⟨fun i => (a.j w i).re + (a.j w i).re, ?_⟩
    change a.p (realIn k (fun i => (a.j w i).re + (a.j w i).re)) = b
    rw [real_trace, map_add, a.pj, zero_add]
    exact hp.symm

def realIso : RVec k ≃ₗ[ℝ] D k :=
  LinearEquiv.ofBijective a.realMap a.realMap_bijective

/-- Finite dimensionality over the reals follows from the surjection
just proved. It gives continuity of the inverse real lift. -/
def realLift (d : HodgeFiber k) : D k →L[ℝ] RVec k := by
  letI : FiniteDimensional ℝ (D k) :=
    Module.Finite.of_surjective d.realMap d.realMap_bijective.2
  exact d.realIso.symm.toLinearMap.toContinuousLinearMap

theorem realLift_apply (x : RVec k) :
    a.realLift (a.p (realCLM k x)) = x := by
  change a.realIso.symm (a.realIso x) = x
  exact a.realIso.symm_apply_apply x

theorem real_frame (e : RVec k ≃ₗ[ℝ] RVec k) :
    ∃ T : RVec k ≃ₗ[ℝ] Cov k,
      ∀ x, T x = a.polar (a.p (realIn k (e x))) := by
  let u := e.trans a.realIso
  let l := (a.polar.toLinearMap.restrictScalars ℝ).comp u.toLinearMap
  have hb : Function.Bijective l := a.polar.bijective.comp u.bijective
  exact ⟨LinearEquiv.ofBijective l hb, fun _ => rfl⟩

private theorem period_bound {r t u v : ℝ} (hr : 1 ≤ r)
    (ht : t < 1 / 2) (hu : u < 1 / 4) (hv : v < 1 / 4)
    (h : r ≤ t * r + v + u) : False := by
  have hr0 : 0 ≤ r := le_trans zero_le_one hr
  have hs := mul_le_mul_of_nonneg_right ht.le hr0
  linarith only [hr, hs, hu, hv, h]

/-- A quantitative small-box argument in moving period coordinates.
The first inequality controls variation of the projection from its value
at the center. The other two put both lifts in a box of width less than
one in the real period frame. -/
theorem small_period (d : HodgeFiber k) (w u v : D k) (m : ZVec k)
    (he : v = u + d.p (integerIn k m))
    (hp : ‖a.realLift‖ * ‖a.p - d.p‖ * ‖realCLM k‖ < (1 : ℝ) / 2)
    (hu : ‖a.realLift‖ * ‖u - w‖ < (1 : ℝ) / 4)
    (hv : ‖a.realLift‖ * ‖v - w‖ < (1 : ℝ) / 4) : v = u := by
  by_cases hm : m = 0
  · subst m
    simpa using he
  let r := integerReal k m
  have hl : 1 ≤ ‖r‖ := integer_norm m hm
  have hr : a.realLift (a.p (realCLM k r)) = r := a.realLift_apply r
  change v = u + d.p (realCLM k r) at he
  have hrepr : a.p (realCLM k r) =
      (a.p - d.p) (realCLM k r) + ((v - w) - (u - w)) := by
    rw [sub_apply, he]
    abel
  have hop : ‖(a.p - d.p) (realCLM k r)‖ ≤
      ‖a.p - d.p‖ * (‖realCLM k‖ * ‖r‖) := by
    exact ((a.p - d.p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((realCLM k).le_opNorm r) (norm_nonneg _))
  have hh : ‖r‖ ≤ ‖a.realLift‖ * ‖a.p - d.p‖ * ‖realCLM k‖ * ‖r‖ +
      ‖a.realLift‖ * ‖v - w‖ + ‖a.realLift‖ * ‖u - w‖ := by
    calc
      ‖r‖ = ‖a.realLift (a.p (realCLM k r))‖ :=
        (congrArg (fun x : RVec k => ‖x‖) hr).symm
      _ ≤ ‖a.realLift‖ * ‖a.p (realCLM k r)‖ := a.realLift.le_opNorm _
      _ ≤ ‖a.realLift‖ * (‖a.p - d.p‖ * (‖realCLM k‖ * ‖r‖) +
            (‖v - w‖ + ‖u - w‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [hrepr]
        exact (norm_add_le _ _).trans (add_le_add hop (norm_sub_le _ _))
      _ = _ := by ring
  exact (period_bound hl hp hu hv hh).elim

end HodgeFiber

/-- Points of the total space of B in pointwise fiber labels. Its topology
is specified by the bundle trivializations below. -/
structure Point (S : Type*) (k : ℕ) where
  base : S
  val : D k

end PeriodCharts
end NzLean.VariationNonabelianHodgeStructure
end
