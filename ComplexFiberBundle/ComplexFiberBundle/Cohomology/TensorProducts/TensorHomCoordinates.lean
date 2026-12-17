import Mathlib.LinearAlgebra.Contraction

/-! # Coordinate changes for the cotangent–vertical tensor

The ring can be the field of a fiber or the ring of holomorphic functions on
a trivializing open. Cotangent indices transform by the inverse dual and
vertical indices by the direct frame change. -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.TensorHomCoordinates

open scoped TensorProduct
open LinearMap

variable {R B B' B'' V V' V'' : Type*} [CommRing R]
  [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B']
  [AddCommGroup B''] [Module R B''] [AddCommGroup V] [Module R V]
  [AddCommGroup V'] [Module R V'] [AddCommGroup V''] [Module R V'']

/-- Simultaneous change of the covector and the vertical-vector coordinates. -/
def change (e : B ≃ₗ[R] B') (v : V ≃ₗ[R] V') :
    Module.Dual R B ⊗[R] V ≃ₗ[R] Module.Dual R B' ⊗[R] V' :=
  TensorProduct.congr e.symm.dualMap v

@[simp] theorem change_tmul (e : B ≃ₗ[R] B') (v : V ≃ₗ[R] V')
    (l : Module.Dual R B) (z : V) :
    change e v (l ⊗ₜ[R] z) = e.symm.dualMap l ⊗ₜ[R] v z :=
  TensorProduct.congr_tmul _ _ _ _

/-- Contraction in the new frame is conjugation of the contracted Hom map. -/
theorem contract_change_apply (e : B ≃ₗ[R] B') (v : V ≃ₗ[R] V')
    (t : Module.Dual R B ⊗[R] V) (w : B') :
    dualTensorHom R B' V' (change e v t) w =
      v (dualTensorHom R B V t (e.symm w)) := by
  induction t using TensorProduct.inductionOn with
  | tmul l z => simp [dualTensorHom_apply, LinearEquiv.dualMap_apply]
  | add a b ha hb => simp [ha, hb]

/-- For finite free base modules the same square relates the two
tensor–Hom isomorphisms used to define the coefficient sheaf in Theorem 3.5. -/
theorem equiv_change [Module.Free R B] [Module.Finite R B]
    [Module.Free R B'] [Module.Finite R B'] (e : B ≃ₗ[R] B') (v : V ≃ₗ[R] V')
    (t : Module.Dual R B ⊗[R] V) :
    dualTensorHomEquiv R B' V' (change e v t) =
      (e.arrowCongr v) (dualTensorHomEquiv R B V t) := by
  ext w
  exact contract_change_apply e v t w

/-- The fiberwise tensor transitions compose on triple overlaps. -/
theorem change_trans (e : B ≃ₗ[R] B') (v : V ≃ₗ[R] V')
    (e' : B' ≃ₗ[R] B'') (v' : V' ≃ₗ[R] V'') :
    (change e v).trans (change e' v') = change (e.trans e') (v.trans v') := by
  unfold change
  rw [← TensorProduct.congr_trans, LinearEquiv.dualMap_trans, LinearEquiv.trans_symm]

/-- A section's two frame evaluations describe the same tensor on an overlap. -/
theorem overlap (e : B ≃ₗ[R] B') (v : V ≃ₗ[R] V')
    (e' : B ≃ₗ[R] B'') (v' : V ≃ₗ[R] V'') (t : Module.Dual R B ⊗[R] V) :
    change (e.symm.trans e') (v.symm.trans v') (change e v t) = change e' v' t := by
  calc
    _ = change (e.trans (e.symm.trans e')) (v.trans (v.symm.trans v')) t :=
      DFunLike.congr_fun (change_trans e v _ _) t
    _ = _ := by
      have he : e.trans (e.symm.trans e') = e' := by
        ext x
        simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      have hv : v.trans (v.symm.trans v') = v' := by
        ext z
        simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      rw [he, hv]

end NonlinearHodge.PaperGeometry.TensorHomCoordinates
