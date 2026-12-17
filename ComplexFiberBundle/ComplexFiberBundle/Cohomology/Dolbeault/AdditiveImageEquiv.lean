import ComplexFiberBundle.Geometry.DolbeaultOperators.GlobalDolbeault
import Mathlib.LinearAlgebra.Quotient.Defs

/-! # The global Dolbeault quotient by the subspace of exact forms

The native mathlib quotient and the quotient used by the signed comparison
identify the same representatives. The equivalence sends the class of every
closed global form to its original class.
-/

noncomputable section
open TopologicalSpace
namespace NonlinearHodge.PaperGeometry

namespace GlobalDolbeault
open CoverDolbeault
variable {X : Type*} [TopologicalSpace X] {F G H : X → Type*}
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
  [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]
  {P : Forms F} {Q : Forms G} {T : Forms H} (D : DolbeaultData P Q T)

/-- Global derivatives form a complex subspace of the closed global forms. -/
abbrev exactSubmodule : Submodule ℂ (Closed D) := LinearMap.range (boundary D)

/-- Global closed forms modulo the submodule of global derivatives. -/
abbrev QuotientModule := Quotient (Submodule.quotientRel (R := ℂ) (M := Closed D) (exactSubmodule D))

/-- The quotient module and the quotient by existence of a global primitive
identify precisely the same representatives. -/
def quotientModuleEquiv : QuotientModule D ≃ H1 D where
  toFun := Quotient.lift (classOf D) (by
    intro a b h
    have e : (Submodule.Quotient.mk a : QuotientModule D) = Submodule.Quotient.mk b := Quotient.sound h
    obtain ⟨t, ht⟩ := (Submodule.Quotient.eq' _).mp e
    apply (class_eq_iff D a b).2
    refine ⟨t, ?_⟩
    have eq := congrArg (fun r : Closed D => r.val) ht
    change D.d0 ⊤ t = -a.val + b.val at eq
    simpa [sub_eq_add_neg, add_comm] using eq)
  invFun := Quotient.lift (fun r => (Submodule.Quotient.mk r : QuotientModule D)) (by
    rintro a b ⟨t, ht⟩
    apply (Submodule.Quotient.eq' _).2
    refine ⟨t, Subtype.ext ?_⟩
    change D.d0 ⊤ t = -a.val + b.val
    simpa [sub_eq_add_neg, add_comm] using ht)
  left_inv q := Submodule.Quotient.induction_on _ q (fun _ => rfl)
  right_inv q := Quotient.inductionOn q (fun _ => rfl)

@[simp] theorem quotientModuleEquiv_mk (r : Closed D) :
    quotientModuleEquiv D (Submodule.Quotient.mk r) = classOf D r := rfl

end GlobalDolbeault

end NonlinearHodge.PaperGeometry
