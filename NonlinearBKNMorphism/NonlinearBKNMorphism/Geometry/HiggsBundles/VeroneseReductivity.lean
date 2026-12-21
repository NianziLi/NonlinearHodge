import NonlinearBKNMorphism.Geometry.FlatBundles.AdmissibleFlatMorphism
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Sum
import NonlinearBKNMorphism.Geometry.FlatBundles.MatrixSubgroupProjections
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

noncomputable section
namespace ComplexFiberBundle.Geometry.HiggsBundles.Veronese

open NzLean.NonlinearHarmonicMetrics.Definition520
open Polynomial
open scoped Polynomial


private theorem unip_minpoly_dvd {m : ℕ} (g : LinearUnits m)
    (h : IsUnipotent g) : ∃ k : ℕ, minpoly ℂ g.val ∣ (X - 1) ^ k := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,minpoly.dvd ℂ g.val (by rw [map_pow, map_sub, aeval_X, map_one]; exact hk)⟩

/-- Powers killing every eigenvalue modulo 1 make the operator unipotent,
including the zero-dimensional space. -/
theorem pow_unip_of_eigen {m d : ℕ} (g : LinearUnits m)
    (h : ∀ z : ℂ, Module.End.HasEigenvalue g.val z → z ^ d = 1) :
    IsUnipotent (g ^ d) := by
  let p := minpoly ℂ g.val
  have hm : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral g.val)
  have div : p ∣ (X ^ d - 1) ^ p.roots.card := by
    have hprod := Multiset.prod_dvd_prod_of_dvd (S := p.roots)
      (fun z => X - C z) (fun _ => X ^ d - 1) (by
        intro z hz
        have h₀ := h z (Module.End.hasEigenvalue_of_isRoot (isRoot_of_mem_roots hz))
        rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, h₀, sub_self])
    rw [← (IsAlgClosed.splits p).eq_prod_roots_of_monic hm,
      Multiset.map_const', Multiset.prod_replicate] at hprod
    exact hprod
  have H := aeval_eq_zero_of_dvd_aeval_eq_zero div (minpoly.aeval ℂ g.val)
  rw [map_pow, map_sub, map_pow, aeval_X, map_one] at H
  refine ⟨p.roots.card, ?_⟩
  rw [Units.val_pow_eq_pow_val]
  exact H

theorem unip_iff_eigen {m : ℕ} (g : LinearUnits m) :
    IsUnipotent g ↔ ∀ z : ℂ, Module.End.HasEigenvalue g.val z → z = 1 := by
  constructor
  · intro h z hz
    obtain ⟨k,hk⟩ := unip_minpoly_dvd g h
    have he := eval_eq_zero_of_dvd_of_eval_eq_zero (x := z) hk
      (Module.End.isRoot_of_hasEigenvalue hz)
    rw [eval_pow, eval_sub, eval_X, eval_one] at he
    exact sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp ⟨k,he⟩)
  · intro h
    have hh := pow_unip_of_eigen (d := 1) g (fun z hz => (pow_one z).trans (h z hz))
    simpa only [pow_one] using hh

theorem eigen_of_pow_unip {m d : ℕ} (g : LinearUnits m)
    (h : IsUnipotent (g ^ d)) (z : ℂ) (hz : Module.End.HasEigenvalue g.val z) :
    z ^ d = 1 := by
  apply (unip_iff_eigen (g ^ d)).mp h (z ^ d)
  rw [Units.val_pow_eq_pow_val]
  exact hz.pow d

/-- Over the complex numbers a unipotent matrix of finite order is the identity. -/
theorem unip_torsion {m d : ℕ} (hd : 0 < d) (g : LinearUnits m)
    (hu : IsUnipotent g) (ht : g ^ d = 1) : g = 1 := by
  have h₀ : g.val ^ d = 1 := by
    rw [← Units.val_pow_eq_pow_val, ht]
    rfl
  have h₁ : minpoly ℂ g.val ∣ X ^ d - 1 :=
    minpoly.dvd ℂ g.val (by rw [map_sub, map_pow, aeval_X, map_one, h₀, sub_self])
  have hsep : (X ^ d - 1 : ℂ[X]).Separable := by
    simpa only [map_one] using
      (separable_X_pow_sub_C (1 : ℂ) (Nat.cast_ne_zero.mpr hd.ne') one_ne_zero)
  obtain ⟨k,hk⟩ := unip_minpoly_dvd g hu
  have h₂ : minpoly ℂ g.val ∣ X - 1 := (hsep.of_dvd h₁).squarefree.isRadical k _ hk
  have h₃ := aeval_eq_zero_of_dvd_aeval_eq_zero h₂ (minpoly.aeval ℂ g.val)
  rw [map_sub, aeval_X, map_one, sub_eq_zero] at h₃
  exact Units.ext h₃

end ComplexFiberBundle.Geometry.HiggsBundles.Veronese
end

noncomputable section

namespace ComplexFiberBundle.Geometry.HiggsBundles.Veronese

open NzLean.NonlinearHarmonicMetrics.Definition520

/-- The equation cutting out matrices having a prescribed eigenvalue,
in the coordinates of the matrix and its inverse. -/
theorem eigen_polynomial (m : ℕ) (μ : ℂ) :
    ∃ P : MvPolynomial (Slot m) ℂ, ∀ g : LinearUnits m,
      Module.End.HasEigenvalue g.val μ ↔ MvPolynomial.eval (entries g) P = 0 := by
  let B : Module.End ℂ (Fin m → ℂ) := μ • 1
  let A : Matrix (Fin m) (Fin m) (MvPolynomial (Slot m) ℂ) :=
    Matrix.of fun i j =>
      MvPolynomial.X (true, i, j) - MvPolynomial.C (LinearMap.toMatrix' B i j)
  refine ⟨A.det, fun g => ?_⟩
  have e : (MvPolynomial.eval (entries g)).mapMatrix A = LinearMap.toMatrix' (g.val - B) := by
    apply Matrix.ext
    intro i j
    change MvPolynomial.eval (entries g) (A i j) = _
    simp only [A, Matrix.of_apply, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.sub_apply]
    have col : (fun k : Fin m => if k = j then (1 : ℂ) else 0) = Pi.single j 1 := by
      funext k
      simp [Pi.single_apply]
    change g.val (fun k : Fin m => if k = j then 1 else 0) i - _ = _
    rw [col]
    rfl
  rw [RingHom.map_det, e, LinearMap.det_toMatrix', Module.End.hasEigenvalue_iff,
    Module.End.eigenspace_def, LinearMap.det_eq_zero_iff_ker_ne_bot]

/-- The dimension gives a uniform exponent, even when the initial
nilpotence witness depends on the matrix. -/
theorem unip_uniform {m : ℕ} (g : LinearUnits m)
    (hu : NzLean.NonlinearHarmonicMetrics.Definition520.IsUnipotent g) :
    (g.val - 1) ^ m = 0 := by
  obtain ⟨k, hk⟩ := hu
  have h := Module.End.ker_pow_le_ker_pow_finrank (g.val - 1) k
  rw [hk, LinearMap.ker_zero, Module.finrank_pi, Fintype.card_fin] at h
  exact LinearMap.ker_eq_top.mp (top_unique h)

end ComplexFiberBundle.Geometry.HiggsBundles.Veronese

end

noncomputable section
namespace ComplexFiberBundle.Geometry.HiggsBundles.Veronese

open NzLean.NonlinearHarmonicMetrics.Definition520

/-- The inverse has the same nilpotence bound, since the two factors
of g⁻¹ - 1 = -g⁻¹ (g - 1) commute. -/
theorem inv_unip {m : ℕ} (g : LinearUnits m)
    (hu : NzLean.NonlinearHarmonicMetrics.Definition520.IsUnipotent g) :
    NzLean.NonlinearHarmonicMetrics.Definition520.IsUnipotent (g⁻¹) := by
  obtain ⟨k, hk⟩ := hu
  have hc : Commute (g⁻¹).val g.val := g.inv_val.trans g.val_inv.symm
  have h : Commute (-(g⁻¹).val) (g.val - 1) :=
    (hc.sub_right (Commute.one_right _)).neg_left
  have e : (g⁻¹).val - 1 = -(g⁻¹).val * (g.val - 1) := by
    refine Eq.trans ?_ (neg_mul (g⁻¹).val (g.val - 1)).symm
    have hmul : (g⁻¹).val * g.val = 1 := g.inv_val
    rw [mul_sub, hmul, mul_one, neg_sub]
  exact ⟨k, by rw [e, h.mul_pow, hk, mul_zero]⟩

private theorem unip_binomial {m k : ℕ} (g : LinearUnits m)
    (hk : (g.val - 1) ^ k = 0) (n : ℕ) :
    (g ^ n).val = ∑ j ∈ Finset.range k, n.choose j • (g.val - 1) ^ j := by
  have hb := (Commute.one_right (g.val - 1)).add_pow n
  rw [sub_add_cancel] at hb
  rw [Units.val_pow_eq_pow_val, hb]
  refine Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_
  · intro j _ hj
    have hle := le_of_not_gt (mt Finset.mem_range.mpr hj)
    rw [pow_eq_zero_of_le hle hk, zero_mul, zero_mul]
  · intro j _ hj
    have hlt : n < j := Nat.lt_of_succ_le (le_of_not_gt (mt Finset.mem_range.mpr hj))
    rw [Nat.choose_eq_zero_of_lt hlt, zero_smul]
  · intro j _ _
    rw [one_pow, mul_one, nsmul_eq_mul']

private theorem unip_action_polynomial {m : ℕ} (g : LinearUnits m)
    (hu : NzLean.NonlinearHarmonicMetrics.Definition520.IsUnipotent g)
    (x : Fin m → ℂ) (a : Fin m) :
    ∃ P : Polynomial ℂ, ∀ n : ℕ, (g ^ n).val x a = P.eval (n : ℂ) := by
  obtain ⟨k, hk⟩ := hu
  refine ⟨∑ j ∈ Finset.range k, descPochhammer ℂ j *
    Polynomial.C (j.factorial : ℂ)⁻¹ * Polynomial.C (((g.val - 1) ^ j) x a), ?_⟩
  intro n
  rw [unip_binomial g hk, LinearMap.sum_apply, Finset.sum_apply, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.smul_apply, Pi.smul_apply, nsmul_eq_mul,
    Nat.cast_choose_eq_descPochhammer_div, div_eq_mul_inv,
    Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C]

/-- Every coordinate, including the inverse block, is polynomial in
the power parameter. Nilpotence gives a bound independent of n. -/
theorem unip_power_polynomial {m : ℕ} (g : LinearUnits m)
    (hu : NzLean.NonlinearHarmonicMetrics.Definition520.IsUnipotent g) (i : Slot m) :
    ∃ P : Polynomial ℂ, ∀ n : ℕ, entries (g ^ n) i = P.eval (n : ℂ) := by
  rcases i with ⟨b, a, c⟩
  let x : Fin m → ℂ := fun j => if j = c then 1 else 0
  cases b
  · obtain ⟨P, hP⟩ := unip_action_polynomial (g⁻¹) (inv_unip g hu) x a
    refine ⟨P, fun n => ?_⟩
    change ((g ^ n)⁻¹).val x a = _
    rw [← inv_pow]
    exact hP n
  · exact unip_action_polynomial g hu x a

end ComplexFiberBundle.Geometry.HiggsBundles.Veronese
end

noncomputable section

namespace ComplexFiberBundle.Geometry.HiggsBundles.Veronese
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates
open scoped BigOperators
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {m n : ℕ}

/-- For an algebraic matrix representation the image of a subgroup's
Zariski closure is exactly the Zariski closure of its image. Both
coordinate projections are applied to the closure of the same graph. -/
theorem graph_image_closure {Γ : Type*} [Group Γ]
    (f : LinearUnits m →* LinearUnits n)
    (hf : ∀ i : Slot n, ∃ P : MvPolynomial (Slot m) ℂ,
      ∀ g, entries (f g) i = MvPolynomial.eval (entries g) P)
    (ρ : Γ →* LinearUnits m) :
    f '' zarClosure (Set.range ρ) = zarClosure (Set.range (f.comp ρ)) := by
  let D := (ρ.prod (f.comp ρ)).range
  let J := productZarClosure (D : Set (LinearUnits m × LinearUnits n))
  have eq (p : LinearUnits m × LinearUnits n) (hp : p ∈ J) :
      p.2 = f p.1 := by
    apply (linearUnitCoordinates n).injective
    funext i
    have fst : PolyMap (productEntries (n := m) (m := n)) entries Prod.fst :=
      fun j => poly_var (productEntries (n := m) (m := n)) (Sum.inl j)
    obtain ⟨P,hP⟩ := hf i
    have hf' : IsPoly entries (fun g : LinearUnits m => entries (f g) i) :=
      ⟨P,fun g => (hP g).symm⟩
    have hs : IsPoly (productEntries (n := m) (m := n))
        (fun x => entries x.2 i) :=
      poly_var (productEntries (n := m) (m := n)) (Sum.inr i)
    apply sub_eq_zero.mp
    refine (hs.sub (hf'.comp fst)).zero_on (D := (D : Set (LinearUnits m × LinearUnits n))) (x := p) ?_ hp
    rintro _ ⟨γ,rfl⟩
    exact sub_self _
  obtain ⟨a,b⟩ := matrix_subgroup_projections D
  have ha : Prod.fst '' (D : Set (LinearUnits m × LinearUnits n)) = Set.range ρ := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
      exact ⟨γ,rfl⟩
    · rintro _ ⟨γ,rfl⟩
      exact ⟨_,⟨γ,rfl⟩,rfl⟩
  have hb : Prod.snd '' (D : Set (LinearUnits m × LinearUnits n)) = Set.range (f.comp ρ) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
      exact ⟨γ,rfl⟩
    · rintro _ ⟨γ,rfl⟩
      exact ⟨_,⟨γ,rfl⟩,rfl⟩
  rw [ha] at a
  rw [hb] at b
  rw [← a,← b]
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨p,hp,eq p hp⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨p.1,⟨p,hp,rfl⟩,(eq p hp).symm⟩

private theorem polynomial_nat_zero (p : Polynomial ℂ)
    (h : ∀ j : ℕ, p.eval (j : ℂ) = 0) : p = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ)))
  rintro _ ⟨j,rfl⟩
  exact h j

private theorem eval_polynomial_curve {I : Type} (c : I → Polynomial ℂ)
    (p : MvPolynomial I ℂ) :
    ∃ q : Polynomial ℂ, ∀ z : ℂ,
      q.eval z = MvPolynomial.eval (fun i => (c i).eval z) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a,fun z => by rw [Polynomial.eval_C,MvPolynomial.eval_C]⟩
  | add p r hp hr =>
    obtain ⟨b,hb⟩ := hp
    obtain ⟨a,ha⟩ := hr
    exact ⟨b+a,fun z => by rw [Polynomial.eval_add,map_add,hb,ha]⟩
  | mul_X p i hp =>
    obtain ⟨b,hb⟩ := hp
    exact ⟨b * c i,fun z => by rw [Polynomial.eval_mul,map_mul,hb,MvPolynomial.eval_X]⟩

private theorem restrict_to_powers (x : LinearUnits m)
    (hx : ∀ i : Slot m, ∃ p : Polynomial ℂ, ∀ j : ℕ,
      entries (x^j) i = p.eval (j : ℂ))
    {F : LinearUnits m → ℂ} (hF : IsPoly entries F) :
    ∃ p : Polynomial ℂ, ∀ j : ℕ, F (x^j) = p.eval (j : ℂ) := by
  choose c hc using hx
  obtain ⟨p,hp⟩ := hF
  obtain ⟨q,hq⟩ := eval_polynomial_curve c p
  refine ⟨q,fun j => ?_⟩
  rw [hq,← hp]
  have eq : entries (x^j) = fun i => (c i).eval (j : ℂ) := funext fun i => hc i j
  rw [eq]

private theorem connected_powers_curve (D : Subgroup (LinearUnits m))
    (hD : zarClosure (D : Set (LinearUnits m)) = (D : Set (LinearUnits m)))
    (x : LinearUnits m) (hx : x ∈ D)
    (hpoly : ∀ i : Slot m, ∃ p : Polynomial ℂ, ∀ j : ℕ, entries (x^j) i = p.eval (j : ℂ)) :
    ∃ s : Set (Slot m → ℂ), s ⊆ entries '' (D : Set (LinearUnits m)) ∧
      entries (1 : LinearUnits m) ∈ s ∧ entries x ∈ s ∧ IsConnected s := by
  choose c hc using hpoly
  let v : ℂ → Slot m → ℂ := fun z i => (c i).eval z
  have hnat (j : ℕ) : entries (x^j) = v j := funext fun i => hc i j
  have hv : Continuous v := continuous_pi fun i => (c i).continuous
  refine ⟨Set.range v,?_,⟨0,?_⟩,⟨1,?_⟩,isConnected_range hv⟩
  · rintro _ ⟨z,rfl⟩
    have hs : Solves entries (D : Set (LinearUnits m)) (v z) := by
      intro P hP
      obtain ⟨q,hq⟩ := eval_polynomial_curve c P
      have e : q = 0 := by
        apply polynomial_nat_zero
        intro j
        rw [hq]
        change MvPolynomial.eval (v j) P = 0
        rw [← hnat]
        exact hP _ (D.pow_mem hx j)
      change MvPolynomial.eval (fun i => (c i).eval z) P = 0
      rw [← hq,e,Polynomial.eval_zero]
    obtain ⟨y,hy⟩ := (linearUnitCoordinates m).realized (v z)
      (fun P hP => hs P (fun a _ => hP a (Set.mem_univ _)))
    refine ⟨y,?_,hy⟩
    rw [←hD]
    change Solves entries (D : Set (LinearUnits m)) (entries y)
    rwa [hy]
  · simpa only [Nat.cast_zero,pow_zero] using (hnat 0).symm
  · simpa only [Nat.cast_one,pow_one] using (hnat 1).symm

private theorem polyDifferencePow (k : ℕ) (v : Fin m → ℂ) (i : Fin m) :
    IsPoly entries (fun g : LinearUnits m => ((g.val - 1) ^ k) v i) := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero,one_apply_eq_self]
    exact poly_const _ _
  | succ k ih =>
    let b : Fin m → Fin m → ℂ := fun j t => if t = j then 1 else 0
    have expand (y : Fin m → ℂ) : (∑ j : Fin m, y j • b j) = y := by
      funext t
      simp [Finset.sum_apply,b,Pi.smul_apply,smul_eq_mul,mul_ite]
    let w : LinearUnits m → Fin m → ℂ := fun g => ((g.val - 1) ^ k) v
    have eq : (fun g : LinearUnits m => ((g.val - 1) ^ (k+1)) v i) =
        fun g => (∑ j : Fin m, w g j * entries g (true,i,j)) - w g i := by
      funext g
      rw [pow_succ',mul_apply_eq_comp,LinearMap.sub_apply,one_apply_eq_self,Pi.sub_apply]
      change g.val (w g) i - w g i = _
      congr 1
      conv_lhs => rw [← expand (w g)]
      rw [map_sum,Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul,Pi.smul_apply,smul_eq_mul]; rfl
    rw [eq]
    exact (poly_sum (a := entries) (fun j (g : LinearUnits m) =>
      w g j * entries g (true,i,j)) (fun j => (ih j).mul (poly_var _ (true,i,j)))).sub (ih i)


private theorem unip_zar {D : Set (LinearUnits m)}
    (hD : ∀ x ∈ D, IsUnipotent x)
    {g : LinearUnits m} (hg : g ∈ zarClosure D) : IsUnipotent g := by
  refine ⟨m,?_⟩
  apply LinearMap.ext
  intro v
  funext i
  have he : ∀ x ∈ D, ((x.val - 1) ^ m) v i = 0 := by
    intro x hx
    rw [unip_uniform x (hD x hx)]
    rfl
  exact (polyDifferencePow m v i).zero_on he hg

/-- In a subgroup all of whose eigenvalues are d-th roots of unity,
the unipotent elements are closed under multiplication.  For x,y
unipotent consider x^j y. Multiply any equation of the unipotent locus
by the determinants testing all nontrivial d-th roots.  The product
vanishes identically in j, while the determinant factor is nonzero at
zero. Cancellation therefore gives the equation at j = 1. -/
private theorem unip_mul_of_spectrum {d : ℕ} (hd : 0 < d)
    (P : Subgroup (LinearUnits m))
    (he : ∀ x ∈ P, ∀ z : ℂ, Module.End.HasEigenvalue x.val z → z ^ d = 1)
    (x y : LinearUnits m) (hx : x ∈ P) (hy : y ∈ P)
    (hpx : ∀ i : Slot m, ∃ p : Polynomial ℂ, ∀ j : ℕ,
      entries (x^j) i = p.eval (j : ℂ))
    (huy : IsUnipotent y) : IsUnipotent (x*y) := by
  classical
  have restrict (F : MvPolynomial (Slot m) ℂ) :
      ∃ p : Polynomial ℂ, ∀ j : ℕ,
        MvPolynomial.eval (entries (x^j * y)) F = p.eval (j : ℂ) := by
    have hF : IsPoly entries (fun g : LinearUnits m => MvPolynomial.eval (entries g) F) :=
      ⟨F,fun _ => rfl⟩
    exact restrict_to_powers x hpx (hF.comp ((linearUnitCoordinates m).right y))
  let s := (Polynomial.nthRootsFinset d (1 : ℂ)).erase 1
  choose r hr using eigen_polynomial m
  choose q hq using fun z => restrict (r z)
  let b : Polynomial ℂ := ∏ z ∈ s, q z
  have hb : b ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro z hz hzero
    have eq := hq z 0
    rw [pow_zero, one_mul, hzero, Polynomial.eval_zero] at eq
    exact (Finset.mem_erase.mp hz).1 ((unip_iff_eigen y).mp huy z ((hr z y).mpr eq))
  have zero (j : ℕ) (h : ¬ IsUnipotent (x^j*y)) : b.eval (j : ℂ) = 0 := by
    rw [unip_iff_eigen] at h
    push Not at h
    obtain ⟨z, hz, hne⟩ := h
    have hmem : z ∈ s := Finset.mem_erase.mpr
      ⟨hne,(Polynomial.mem_nthRootsFinset hd (1 : ℂ)).mpr
        (he _ (P.mul_mem (P.pow_mem hx j) hy) z hz)⟩
    unfold b
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hmem (by rw [← hq]; exact (hr z _).mp hz)
  refine unip_zar (D := {g : LinearUnits m | IsUnipotent g}) (fun _ hg => hg) ?_
  intro F hF
  obtain ⟨p, hp⟩ := restrict F
  have eq : p*b = 0 := by
    apply polynomial_nat_zero
    intro j
    rw [Polynomial.eval_mul,← hp]
    by_cases hu : IsUnipotent (x^j*y)
    · rw [hF _ hu,zero_mul]
    · rw [zero j hu,mul_zero]
  have hz := hp 1
  rw [pow_one,(mul_eq_zero.mp eq).resolve_right hb,Polynomial.eval_zero] at hz
  exact hz

private theorem unip_conj (a x : LinearUnits m) (h : IsUnipotent x) :
    IsUnipotent (a*x*a⁻¹) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  have eq : (a*x*a⁻¹).val - 1 = a.val * (x.val-1) * (a⁻¹).val := by
    rw [Units.val_mul,Units.val_mul,mul_sub,sub_mul,mul_one,Units.mul_inv]
  rw [eq,Units.conj_pow,hk,mul_zero,zero_mul]

private theorem connected_unip_group
    (V : Subgroup (LinearUnits m))
    (hclosed : zarClosure (V : Set (LinearUnits m)) = (V : Set (LinearUnits m)))
    (hu : ∀ x ∈ V, IsUnipotent x) :
    IsConnected (entries '' (V : Set (LinearUnits m))) := by
  refine ⟨⟨entries (1 : LinearUnits m),1,V.one_mem,rfl⟩,?_⟩
  apply isPreconnected_of_forall_pair
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  obtain ⟨s,hsub,h1,hx',hs⟩ := connected_powers_curve V hclosed x hx
    (unip_power_polynomial x (hu x hx))
  obtain ⟨t,htsub,h1',hy',ht⟩ := connected_powers_curve V hclosed y hy
    (unip_power_polynomial y (hu y hy))
  exact ⟨s ∪ t,Set.union_subset hsub htsub,Or.inl hx',Or.inr hy',
    (hs.union ⟨_,h1,h1'⟩ ht).isPreconnected⟩

/-- A regular representation for which unipotent images force all
eigenvalues upstairs to be roots of a fixed positive order preserves
triviality of the unipotent radical of the monodromy closure. -/
theorem reductive_image {Γ : Type*} [Group Γ] {m n d : ℕ} (hd : 0 < d)
    (f : LinearUnits m →* LinearUnits n)
    (hf : ∀ i : Slot n, ∃ P : MvPolynomial (Slot m) ℂ,
      ∀ g, entries (f g) i = MvPolynomial.eval (entries g) P)
    (hk : ∀ g, IsUnipotent (f g) → ∀ z : ℂ, Module.End.HasEigenvalue g.val z → z ^ d = 1)
    (ρ : Γ →* LinearUnits m)
    (hr : TrivialUnipotentRadical (zarClosure (Set.range ρ))) :
    TrivialUnipotentRadical (zarClosure (Set.range (f.comp ρ))) := by
  rw [← graph_image_closure f hf ρ]
  intro U hsub hcl _ hnormal huni
  let L := (linearUnitCoordinates m).closureSubgroup ρ.range
  let P := L ⊓ U.comap f
  have he : ∀ x ∈ P, ∀ z : ℂ, Module.End.HasEigenvalue x.val z → z ^ d = 1 :=
    fun x hx => hk x (huni _ hx.2)
  let V : Subgroup (LinearUnits m) :=
    { carrier := {x | x ∈ P ∧ IsUnipotent x}
      one_mem' := ⟨P.one_mem,⟨1,by rw [pow_one]; exact sub_self _⟩⟩
      mul_mem' := by
        intro x y hx hy
        exact ⟨P.mul_mem hx.1 hy.1, unip_mul_of_spectrum hd P he x y hx.1 hy.1
          (unip_power_polynomial x hx.2) hy.2⟩
      inv_mem' := fun {x} hx => ⟨P.inv_mem hx.1,inv_unip x hx.2⟩ }
  have hV : zarClosure (V : Set (LinearUnits m)) = (V : Set (LinearUnits m)) := by
    refine Set.Subset.antisymm ?_ (subset_zar entries _)
    intro x hx
    refine ⟨⟨?_,?_⟩,unip_zar (D := (V : Set (LinearUnits m))) (fun _ hv => hv.2) hx⟩
    · change x ∈ zarClosure (Set.range ρ)
      intro F hF
      exact hx F (fun _ hv => hv.1.1 F hF)
    · change f x ∈ (U : Set (LinearUnits n))
      rw [←hcl]
      have hreg : PolyMap entries entries f := by
        intro i
        obtain ⟨F,hF⟩ := hf i
        exact ⟨F,fun g => (hF g).symm⟩
      exact hreg.maps_zar (D := (V : Set (LinearUnits m))) (E := (U : Set (LinearUnits n)))
        (fun _ hv => subset_zar entries _ hv.1.2) hx
  have hn : ∀ g ∈ zarClosure (Set.range ρ), ∀ x ∈ V, g*x*g⁻¹ ∈ V := by
    intro g hg x hx
    refine ⟨⟨L.mul_mem (L.mul_mem hg hx.1.1) (L.inv_mem hg),?_⟩,unip_conj g x hx.2⟩
    change f (g*x*g⁻¹) ∈ U
    rw [map_mul,map_mul,map_inv]
    exact hnormal _ ⟨g,hg,rfl⟩ _ hx.1.2
  have htriv : ∀ x ∈ V, x = 1 := hr V (fun _ hv => hv.1.1) hV
    (connected_unip_group V hV (fun _ hv => hv.2)) hn (fun _ hv => hv.2)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hsub hy
  have hxP : x ∈ P := ⟨hx,hy⟩
  have hpow : x ^ d ∈ V := ⟨P.pow_mem hxP d,pow_unip_of_eigen x (he x hxP)⟩
  apply unip_torsion hd _ (huni _ hy)
  rw [← map_pow,htriv _ hpow,map_one]

end ComplexFiberBundle.Geometry.HiggsBundles.Veronese
end
