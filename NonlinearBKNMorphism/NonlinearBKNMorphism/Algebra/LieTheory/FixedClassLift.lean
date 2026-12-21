import NonlinearBKNMorphism.Geometry.FlatBundles.AdmissibleFlatMorphism
import NonlinearBKNMorphism.Geometry.AssociatedBundles.FiniteSplittingOfReductiveAction
import Batteries.Tactic.OpenPrivate
/-!
# Fixed representatives under reductive monodromy

This file uses the definition of reductivity in terms of a compact
complexification and finitely many components (paper, line 1052)
for the Zariski closure of the image (line 314). The closure is
computed using the entries of the matrix and its inverse.

In a faithful closed matrix realization one can take `L` to be the
matrix Lie algebra. The argument works on the ambient endomorphisms
and places the result in `L` by membership, so it does not require
choosing a basis or a complement in that Lie algebra.

This lemma does not prove the comparison with the alternative
unipotent-radical predicate of Definition520 or construct a faithful
linearization of an abstract complex Lie group.
-/

open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.HolomorphicTau
open private invariantRetract linearRetract from NonlinearBKNMorphism.Geometry.AssociatedBundles.FiniteSplittingOfReductiveAction
open NzLean.NonlinearHarmonicMetrics.Definition520
open scoped ContDiff
noncomputable section
namespace ComplexFiberBundle.Algebra.LieGroups.FixedClassLift

universe u
variable {G : ComplexManifold.{u}} [Group G.carrier]
variable {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
/-- Invariance extends from the given subgroup to its closure whenever
vanishing of matrix coefficients extends. The lift is obtained by subtracting
the averaged projection, without an invariant complement as input. -/
theorem fixedClass {Γ : Type*} [Group Γ] (red : Reductive G) (T : HolRep G V)
    (ρ : Γ →* G.carrier)
    (dense : ∀ (v : V) (l : V →ₗ[ℂ] ℂ),
      (∀ γ, l (T.act (ρ γ) v) = 0) → ∀ g, l (T.act g v) = 0)
    (N : Submodule ℂ V) (hn : ∀ γ, ∀ v ∈ N, T.act (ρ γ) v ∈ N)
    (x : V) (hx : ∀ γ, T.act (ρ γ) x - x ∈ N) :
    ∃ b : V, b - x ∈ N ∧ ∀ γ, T.act (ρ γ) b = b := by
  have inv (g : G.carrier) (v : V) (hv : v ∈ N) : T.act g v ∈ N := by
    apply (Submodule.Quotient.mk_eq_zero N).mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro l
    apply dense v (l.comp N.mkQ) _ g
    intro γ
    change l (Submodule.Quotient.mk (T.act (ρ γ) v) : V ⧸ N) = 0
    rw [(Submodule.Quotient.mk_eq_zero N).mpr (hn γ v hv), map_zero]
  obtain ⟨p,hp⟩ := linearRetract N.subtype N.subtype_injective
  let R : HolRep G N := {
    act := fun g => ((T.act g).comp N.subtype).codRestrict N (fun v => inv g v v.property)
    atOne := fun v => Subtype.ext (T.atOne v)
    atMul := fun g h v => Subtype.ext (T.atMul g h v)
    hol := by
      intro g v l
      have h := T.hol g v (l.comp p)
      have e (a : G.carrier) :
          p (T.act a v) = (⟨T.act a v, inv a v v.property⟩ : N) :=
        hp ⟨T.act a v, inv a v v.property⟩
      simp only [LinearMap.comp_apply, e] at h
      exact h }
  obtain ⟨q,hq,hT⟩ := invariantRetract red R T N.subtype (fun _ _ => rfl) p hp
  refine ⟨x - q x, ?_, ?_⟩
  · rw [sub_right_comm, sub_self, zero_sub]
    exact N.neg_mem (q x).property
  intro γ
  have k := hq ⟨_,hx γ⟩
  have e : q (T.act (ρ γ) x - x) = ⟨_,hx γ⟩ := k
  rw [map_sub, hT] at e
  have z : T.act (ρ γ) (q x) - q x = T.act (ρ γ) x - x :=
    congrArg Subtype.val e
  rw [map_sub]
  apply sub_eq_zero.mp
  rw [sub_sub_sub_comm, z, sub_self]

section MatrixModel

variable {n : ℕ}
abbrev Mat (n : ℕ) := Module.End ℂ (Fin n → ℂ)

def e (j : Fin n) (i : Fin n) : ℂ := if i = j then 1 else 0

def elem (i j : Fin n) : Mat n := (LinearMap.proj j).smulRight (e i)

theorem matrix_expansion (A : Mat n) :
    ∑ i, ∑ j, A (e j) i • elem i j = A := by
  apply LinearMap.ext
  intro z
  have hz : ∑ j, z j • e j = z := by
    funext i
    simp [e, mul_ite]
  funext i
  conv => rhs; rw [← hz,map_sum]
  simp [LinearMap.sum_apply, elem, e, mul_ite, mul_comm]

def conjugate (g : LinearUnits n) : Mat n →ₗ[ℂ] Mat n where
  toFun x := g.val * x * (g⁻¹).val
  map_add' x y := by simp only [mul_add, add_mul]
  map_smul' a x := by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]

theorem coefficient (g : LinearUnits n) (x : Mat n) (l : Mat n →ₗ[ℂ] ℂ) :
    l (conjugate g x) =
      ∑ i, ∑ j, ∑ k, ∑ m,
        entries g (false,i,j) * (entries g (true,k,m) * l (elem k m * x * elem i j)) := by
  change l (g.val * x * (g⁻¹).val) = _
  conv => lhs; rw [← matrix_expansion g.val, ← matrix_expansion (g⁻¹).val]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
    map_smul, smul_eq_mul]
  rfl

def coeffPoly (x : Mat n) (l : Mat n →ₗ[ℂ] ℂ) : MvPolynomial (Slot n) ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ m,
    MvPolynomial.X (false,i,j) * (MvPolynomial.X (true,k,m) *
      MvPolynomial.C (l (elem k m * x * elem i j)))

theorem eval_coeffPoly (g : LinearUnits n) (x : Mat n) (l : Mat n →ₗ[ℂ] ℂ) :
    MvPolynomial.eval (entries g) (coeffPoly x l) = l (conjugate g x) := by
  rw [coefficient]
  simp only [coeffPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

variable {H : ComplexManifold.{0}} [Group H.carrier]

def adRep (ι : H.carrier →* LinearUnits n)
    (hι : ∀ h (t : Slot n), ScalarAt H h (fun k => entries (ι k) t)) : HolRep H (Mat n) where
  act h := conjugate (ι h)
  atOne x := by change (ι 1).val * x * ((ι 1)⁻¹).val = x; simp
  atMul g h x := by
    change (ι (g * h)).val * x * ((ι (g * h))⁻¹).val =
      (ι g).val * ((ι h).val * x * ((ι h)⁻¹).val) * ((ι g)⁻¹).val
    simp [mul_assoc]
  hol h x l := by
    simp_rw [coefficient]
    unfold ScalarAt at *
    refine ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ =>
      ContDiffAt.sum (fun k _ => ContDiffAt.sum (fun m _ => ?_))))
    exact (hι h (false,i,j)).mul ((hι h (true,k,m)).mul contDiffAt_const)

variable {Γ : Type*} [Group Γ]

/-- The adjoint action is tested by actual polynomial functions on GL(n),
so vanishing on monodromy extends to its matrix Zariski closure. -/
theorem dense_ad (ι : H.carrier →* LinearUnits n)
    (hι : ∀ h (t : Slot n), ScalarAt H h (fun k => entries (ι k) t))
    (ρ : Γ →* H.carrier)
    (cl : Set.range ι = zarClosure (Set.range (ι.comp ρ)))
    (v : Mat n) (l : Mat n →ₗ[ℂ] ℂ)
    (e0 : ∀ a, l ((adRep ι hι).act (ρ a) v) = 0) :
    ∀ g, l ((adRep ι hι).act g v) = 0 := by
  intro g
  have mem : ι g ∈ zarClosure (Set.range (ι.comp ρ)) := cl ▸ Set.mem_range_self g
  change l (conjugate (ι g) v) = 0
  rw [← eval_coeffPoly]
  apply mem
  rintro y ⟨a,rfl⟩
  rw [eval_coeffPoly]
  exact e0 a

/-- Reductivity in the sense of the paper (lines 314, 1052) for the
Zariski closure in a faithful holomorphic matrix presentation. -/
def ReductiveMonodromy (ρ : Γ →* LinearUnits n) : Prop :=
  ∃ (H : ComplexManifold.{0}) (_ : Group H.carrier)
      (ι : H.carrier →* LinearUnits n), Function.Injective ι ∧
    Set.range ι = zarClosure (Set.range ρ) ∧
    (∀ h (t : Slot n), ScalarAt H h (fun k => entries (ι k) t)) ∧ Reductive H

theorem liftAdjointFixed (ρ : Γ →* LinearUnits n) (red : ReductiveMonodromy ρ)
    (L N : Submodule ℂ (Mat n)) (le : N ≤ L)
    (hn : ∀ γ, ∀ v ∈ N, conjugate (ρ γ) v ∈ N)
    (x : Mat n) (xl : x ∈ L) (hx : ∀ γ, conjugate (ρ γ) x - x ∈ N) :
    ∃ b ∈ L, b - x ∈ N ∧ ∀ γ, conjugate (ρ γ) b = b := by
  obtain ⟨H,grp,ι,inj,cl,hι,hr⟩ := red
  have mem (a : Γ) : ρ a ∈ Set.range ι := by
    rw [cl]
    exact fun _P hp => hp (ρ a) (Set.mem_range_self a)
  choose f hf using mem
  let σ : Γ →* H.carrier :=
    { toFun := f
      map_one' := inj (by rw [hf,map_one,map_one])
      map_mul' a b := inj (by rw [hf,map_mul,map_mul,hf,hf]) }
  have eισ : ι.comp σ = ρ := MonoidHom.ext hf
  have eσ (a : Γ) (v : Mat n) : (adRep ι hι).act (σ a) v = conjugate (ρ a) v := by
    change conjugate (ι (f a)) v = _
    rw [hf]
  obtain ⟨b,hb,eq⟩ := fixedClass hr (adRep ι hι) σ
    (dense_ad ι hι σ (by rw [eισ,cl])) N
    (fun a v hv => by rw [eσ]; exact hn a v hv) x
    (fun a => by rw [eσ]; exact hx a)
  refine ⟨b,?_,hb,fun a => by rw [← eσ]; exact eq a⟩
  simpa only [sub_add_cancel] using L.add_mem (le hb) xl

end MatrixModel
end ComplexFiberBundle.Algebra.LieGroups.FixedClassLift
end
