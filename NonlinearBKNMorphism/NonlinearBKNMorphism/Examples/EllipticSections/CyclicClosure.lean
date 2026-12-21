import NonlinearBKNMorphism.Geometry.FlatBundles.MatrixSubgroupProjections
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Unipotence of conjugate powers and centralizers

A matrix conjugate to all its positive powers is unipotent. Consequently
a nontrivial closed, connected, normal centralizer consisting of such
matrices obstructs reductivity in the sense of Definition 5.20.
-/

noncomputable section

namespace NonlinearBKNMorphism.Examples.EllipticSections.CyclicClosure

open NzLean.NonlinearHarmonicMetrics.Definition520 Module Module.End Set
open scoped Classical

variable {n : ℕ} {g : LinearUnits n}

private lemma invertible_injective (x : LinearUnits n) :
    Function.Injective x.val := by
  intro u v h
  simpa only [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self] using
    congrArg ((x⁻¹).val) h

private lemma eigenvalue_order
    (hc : ∀ m : ℕ, 0 < m → ∃ x : LinearUnits n, x * g ^ m = g * x)
    (a : ℂ) (ha : g.val.HasEigenvalue a) : IsOfFinOrder a := by
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  have hne : a ≠ 0 := by
    intro e
    apply hv.2
    apply invertible_injective g
    rw [hv.apply_eq_smul, e, zero_smul, map_zero]
  have he (k : ℕ) : g.val.HasEigenvalue (a ^ (k+1)) := by
    obtain ⟨x,hx⟩ := hc (k+1) (Nat.succ_pos k)
    apply hasEigenvalue_of_hasEigenvector (x := x.val v)
    refine ⟨mem_eigenspace_iff.mpr ?_, ?_⟩
    · have heq := congrArg (fun u : LinearUnits n => u.val v) hx
      change (x.val * (g ^ (k+1)).val) v = (g.val * x.val) v at heq
      rw [Units.val_pow_eq_pow_val, mul_apply_eq_comp, mul_apply_eq_comp,
        hv.pow_apply, map_smul] at heq
      exact heq.symm
    · exact fun e => hv.2 ((invertible_injective x) (e.trans (map_zero x.val).symm))
  obtain ⟨i,j,hij,heq⟩ := (finite_hasEigenvalue g.val).exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => a ^ (k+1)) he
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨j-i, Nat.sub_pos_of_lt hij, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (i+1) hne)
  rw [← pow_add, show i+1+(j-i) = j+1 by omega, heq, mul_one]

private lemma common_power
    (hc : ∀ m : ℕ, 0 < m → ∃ x : LinearUnits n, x * g ^ m = g * x) :
    ∃ m : ℕ, 0 < m ∧ ∀ a, g.val.HasEigenvalue a → a ^ m = 1 := by
  let F := (finite_hasEigenvalue g.val).toFinset
  have hm (a : ℂ) : a ∈ F ↔ g.val.HasEigenvalue a := Set.Finite.mem_toFinset _
  refine ⟨∏ a ∈ F, orderOf a, Finset.prod_pos ?_, ?_⟩
  · exact fun a ha => (eigenvalue_order hc a ((hm a).mp ha)).orderOf_pos
  · intro a ha
    exact orderOf_dvd_iff_pow_eq_one.mp
      (Finset.dvd_prod_of_mem _ ((hm a).mpr ha))


private lemma unipotent_power {m : ℕ}
    (hm : ∀ a, g.val.HasEigenvalue a → a ^ m = 1) : IsUnipotent (g ^ m) := by
  let d := finrank ℂ (Fin n → ℂ)
  let A := g.val
  refine ⟨d, ?_⟩
  rw [Units.val_pow_eq_pow_val]
  change (A ^ m - 1) ^ d = 0
  apply LinearMap.ext
  intro v
  change ((A ^ m - 1) ^ d) v = 0
  have htop : v ∈ ⨆ a, A.maxGenEigenspace a := by
    rw [iSup_maxGenEigenspace_eq_top]; exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun u => ((A ^ m - 1) ^ d) u = 0) htop ?_ (map_zero _) ?_
  · intro a w hw
    by_cases h : w = 0
    · rw [h, map_zero]
    have ha : A.HasEigenvalue a := by
      apply (hasUnifEigenvalue_iff_hasUnifEigenvalue_one (show 0 < (⊤ : ℕ∞) by simp)).mp
      exact fun e => h (by rwa [show A.maxGenEigenspace a = ⊥ from e, Submodule.mem_bot] at hw)
    rw [maxGenEigenspace_eq_genEigenspace_finrank, mem_genEigenspace_nat, LinearMap.mem_ker] at hw
    let B : End ℂ (Fin n → ℂ) := a • 1
    have he : B ^ m = 1 := by simp [B, smul_pow, hm a ha]
    have hAB : Commute A B := (Commute.one_right A).smul_right a
    have hq : Commute
        (∑ i ∈ Finset.range m, A ^ i * B ^ (m - 1 - i)) (A - B) := by
      apply Commute.sum_left
      intro i _
      exact (((Commute.refl A).sub_right hAB).pow_left i).mul_left
        ((hAB.symm.sub_right (Commute.refl B)).pow_left _)
    have hgeom := hAB.geom_sum₂_mul m
    rw [he] at hgeom
    rw [← hgeom, hq.mul_pow, mul_apply_eq_comp]
    change ((A - B) ^ d) w = 0 at hw
    rw [hw,map_zero]
  · intro x y hx hy
    rw [map_add,hx,hy,add_zero]

/-- A matrix conjugate to each of its positive powers must be unipotent. -/
theorem unipotent
    (hc : ∀ m : ℕ, 0 < m → ∃ x : LinearUnits n, x * g ^ m = g * x) :
    IsUnipotent g := by
  obtain ⟨m,hpos,hm⟩ := common_power hc
  obtain ⟨x,hx⟩ := hc m hpos
  obtain ⟨k,hk⟩ := unipotent_power hm
  refine ⟨k, ?_⟩
  have hval : x.val * (g ^ m).val = g.val * x.val := congrArg Units.val hx
  have hpow (j : ℕ) : (g.val - 1) ^ j * x.val = x.val * ((g ^ m).val - 1) ^ j := by
    induction j with
    | zero => rw [pow_zero,pow_zero,mul_one,one_mul]
    | succ j ih =>
      have he : (g.val - 1) * x.val = x.val * ((g ^ m).val - 1) := by
        rw [sub_mul, mul_sub, hval, one_mul, mul_one]
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, he, mul_assoc, ← pow_succ']
  have ht := congrArg (fun a : End ℂ (Fin n → ℂ) => a * (x⁻¹).val) (hpow k)
  simpa only [hk,mul_zero,zero_mul,mul_assoc,Units.mul_inv,mul_one] using ht


open ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates

/-- Polynomial coordinates give continuous extensions of left translation
to the ambient space of matrix and inverse-matrix entries. -/
theorem continuous_left (u : LinearUnits n) :
    ∃ T : (Slot n → ℂ) → (Slot n → ℂ), Continuous T ∧
      ∀ v : LinearUnits n, T (entries v) = entries (u * v) := by
  choose p hp using (linearUnitCoordinates n).left u
  exact ⟨fun s i => MvPolynomial.eval s (p i),
    continuous_pi fun i => MvPolynomial.continuous_eval (p i),
    fun v => funext fun i => hp i v⟩

theorem continuous_right (u : LinearUnits n) :
    ∃ T : (Slot n → ℂ) → (Slot n → ℂ), Continuous T ∧
      ∀ v : LinearUnits n, T (entries v) = entries (v * u) := by
  choose p hp using (linearUnitCoordinates n).right u
  exact ⟨fun s i => MvPolynomial.eval s (p i),
    continuous_pi fun i => MvPolynomial.continuous_eval (p i),
    fun v => funext fun i => hp i v⟩

/-- Centralizers are closed in the matrix coordinates used to test the
unipotent radical. -/
theorem centralizer_closed (G : ReductiveGroup) (u : G.Points) :
    let U := G.subgroup ⊓ Subgroup.centralizer ({u.val} : Set (LinearUnits G.n))
    zarClosure (U : Set (LinearUnits G.n)) = U := by
  intro U
  apply Subset.antisymm
  · intro y hy
    refine ⟨?_,Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    · have h : y ∈ zarClosure (G.subgroup : Set (LinearUnits G.n)) :=
        fun p hp => hy p fun x hx => hp x hx.1
      rwa [G.closed] at h
    apply (linearUnitCoordinates _).injective
    funext i
    obtain ⟨p,hp⟩ := ((linearUnitCoordinates _).right u.val i).sub
      ((linearUnitCoordinates _).left u.val i)
    dsimp only at hp
    apply sub_eq_zero.mp
    rw [← hp]
    refine hy p ?_
    intro x hx
    rw [hp,(Subgroup.mem_centralizer_singleton_iff.mp hx.2).eq,sub_self]
  · exact fun _ hx _ hp => hp _ hx


private theorem product_entry (g h : LinearUnits n) (i j : Fin n) :
    entries (g * h) (true,i,j) =
      ∑ k : Fin n, entries h (true,k,j) * entries g (true,i,k) := by
  let e := fun j k : Fin n => if k = j then (1 : ℂ) else 0
  have hs (v : Fin n → ℂ) : v = ∑ k : Fin n, v k • e k := by
    funext l
    simp [Finset.sum_apply,e]
  change g.val (h.val (e j)) i = _
  rw [hs (h.val (e j)),map_sum,Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  rfl

theorem continuous_mul {X : Type} [TopologicalSpace X] (f g : X → LinearUnits n)
    (hf : Continuous (fun x => entries (f x)))
    (hg : Continuous (fun x => entries (g x))) :
    Continuous (fun x => entries (f x * g x)) := by
  apply continuous_pi
  rintro ⟨b,i,j⟩
  cases b
  · change Continuous (fun x => entries ((f x * g x)⁻¹) (true,i,j))
    simp only [mul_inv_rev, product_entry]
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_apply (false,k,j)).comp hf).mul ((continuous_apply (false,i,k)).comp hg)
  · simp only [product_entry]
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_apply (true,k,j)).comp hg).mul ((continuous_apply (true,i,k)).comp hf)

theorem continuous_inv {X : Type} [TopologicalSpace X] (f : X → LinearUnits n)
    (hf : Continuous (fun x => entries (f x))) :
    Continuous (fun x => entries (f x)⁻¹) := by
  apply continuous_pi
  intro i
  obtain ⟨p,hp⟩ := (linearUnitCoordinates _).inv i
  exact ((MvPolynomial.continuous_eval p).comp hf).congr (fun x => hp (f x))


theorem compact_commutant {G : ReductiveGroup} (u : G.Points) (K : Set G.Points)
    (hk : IsCompact (G.coord '' K)) :
    IsCompact (G.coord '' {v | v ∈ K ∧ Commute v u}) := by
  obtain ⟨L,hL,eL⟩ := continuous_left u.val
  obtain ⟨R,hR,eR⟩ := continuous_right u.val
  have he : G.coord '' {v | v ∈ K ∧ Commute v u} =
      (G.coord '' K) ∩ {w | R w = L w} := by
    ext w
    constructor
    · rintro ⟨v,⟨hv,hc⟩,rfl⟩
      refine ⟨⟨v,hv,rfl⟩,?_⟩
      change R (entries v.val) = L (entries v.val)
      rw [eR,eL]
      exact congrArg G.coord hc.eq
    · rintro ⟨⟨v,hv,rfl⟩,hw⟩
      refine ⟨v,⟨hv,?_⟩,rfl⟩
      change R (entries v.val) = L (entries v.val) at hw
      rw [eR,eL] at hw
      exact Subtype.ext ((linearUnitCoordinates _).injective hw)
  rw [he]
  exact hk.inter_right (isClosed_eq hR hL)

/-- Centralizing a single group element is an algebraic condition.
If its centralizer is connected and normal with conjugate positive
powers, reductivity forces this element to be trivial. -/
theorem centralizer_trivial {G : ReductiveGroup} (u : G.Points)
    (hcon : IsConnected (G.coord '' {v | Commute v u}))
    (hnor : ∀ x v : G.Points, Commute v u → Commute (x*v*x⁻¹) u)
    (hpow : ∀ v : G.Points, Commute v u →
      ∀ m : ℕ, 0 < m → ∃ x : G.Points, x * v ^ m = v * x) :
    u = 1 := by
  let U := G.subgroup ⊓ Subgroup.centralizer ({u.val} : Set (LinearUnits G.n))
  have mem (v : G.Points) : v.val ∈ U ↔ Commute v u := by
    constructor
    · exact fun hv => Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp hv.2).eq
    · exact fun hv => ⟨v.property,Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val hv.eq)⟩
  have hc : IsConnected (entries '' (U : Set (LinearUnits G.n))) := by
    have e : entries '' (U : Set (LinearUnits G.n)) = G.coord '' {v | Commute v u} := by
      apply Subset.antisymm
      · rintro _ ⟨v,hv,rfl⟩
        exact ⟨⟨v,hv.1⟩,(mem ⟨v,hv.1⟩).mp hv,rfl⟩
      · rintro _ ⟨v,hv,rfl⟩
        exact ⟨v.val,(mem v).mpr hv,rfl⟩
    rwa [e]
  apply Subtype.ext
  refine G.reductive U (fun _ hv => hv.1) (centralizer_closed G u)
    hc ?_ ?_ u.val ((mem u).mpr (Commute.refl _))
  · intro x hx v hv
    let p : G.Points := ⟨x,hx⟩
    let q : G.Points := ⟨v,hv.1⟩
    exact (mem (p*q*p⁻¹)).mpr (hnor p q ((mem q).mp hv))
  · intro v hv
    let q : G.Points := ⟨v,hv.1⟩
    apply unipotent
    intro m hm
    obtain ⟨x,hx⟩ := hpow q ((mem q).mp hv) m hm
    exact ⟨x.val,congrArg Subtype.val hx⟩

end NonlinearBKNMorphism.Examples.EllipticSections.CyclicClosure
