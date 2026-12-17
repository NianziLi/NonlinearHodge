import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # The tensor product of section modules on a common trivializing open

For a ring of holomorphic functions `R`, the entries of a pure tensor in two
frames are products in `R`. This construction also works over any commutative
semiring, and commutes with restriction of its scalar functions.
-/

noncomputable section

open scoped TensorProduct

namespace NonlinearHodge.PaperGeometry.LocalFreeTensorSections

universe u v w

variable (R : Type u) [CommSemiring R] (I : Type v) (J : Type w) [Finite J]

/-- Coordinates of the tensor of two free section modules. -/
def coordinates : ((I → R) ⊗[R] (J → R)) ≃ₗ[R] (I × J → R) := by
  classical
  letI := Fintype.ofFinite J
  let flatten : (J → I → R) ≃ₗ[R] (I × J → R) :=
    { toFun := fun f p => f p.2 p.1
      invFun := fun f j i => f (i,j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (TensorProduct.piScalarRight R R (I → R) J).trans flatten

@[simp] theorem coordinates_tmul (a : I → R) (b : J → R) (p : I × J) :
    coordinates R I J (a ⊗ₜ[R] b) p = a p.1 * b p.2 := by
  classical
  letI := Fintype.ofFinite J
  change (TensorProduct.piScalarRight R R (I → R) J (a ⊗ₜ[R] b)) p.2 p.1 = _
  simp [mul_comm]

variable {R I J} {M N : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Tensor coordinates in a specified pair of frames of section modules. -/
def ofFrames (e : M ≃ₗ[R] (I → R)) (f : N ≃ₗ[R] (J → R)) :
    (M ⊗[R] N) ≃ₗ[R] (I × J → R) :=
  (TensorProduct.congr e f).trans (coordinates R I J)

@[simp] theorem ofFrames_tmul (e : M ≃ₗ[R] (I → R)) (f : N ≃ₗ[R] (J → R))
    (a : M) (b : N) (p : I × J) :
    ofFrames e f (a ⊗ₜ[R] b) p = e a p.1 * f b p.2 := by
  simp [ofFrames]

variable {T : Type*} [CommSemiring T]

/-- The map on local tensor sections induced by restriction of scalars
between two rings of functions, written in fixed frames. -/
def restrictScalars (ρ : R →+* T) (x : (I → R) ⊗[R] (J → R)) :
    (I → T) ⊗[T] (J → T) :=
  (coordinates T I J).symm (fun p => ρ (coordinates R I J x p))

@[simp] theorem coordinates_restrictScalars (ρ : R →+* T)
    (x : (I → R) ⊗[R] (J → R)) (p : I × J) :
    coordinates T I J (restrictScalars ρ x) p = ρ (coordinates R I J x p) := by
  simp [restrictScalars]

/-- Restriction of tensor sections is semilinear over the restriction map of
scalar functions. This is the form used by presheaves of modules. -/
def restrictionMap (ρ : R →+* T) :
    ((I → R) ⊗[R] (J → R)) →ₛₗ[ρ] ((I → T) ⊗[T] (J → T)) where
  toFun := restrictScalars ρ
  map_add' x y := by
    apply (coordinates T I J).injective
    funext p
    simp
  map_smul' r x := by
    apply (coordinates T I J).injective
    funext p
    simp

@[simp] theorem restrictScalars_tmul (ρ : R →+* T) (a : I → R) (b : J → R) :
    restrictScalars ρ (a ⊗ₜ[R] b) = (ρ ∘ a) ⊗ₜ[T] (ρ ∘ b) := by
  apply (coordinates T I J).injective
  funext p
  simp

@[simp] theorem restrictScalars_id (x : (I → R) ⊗[R] (J → R)) :
    restrictScalars (RingHom.id R) x = x := by
  apply (coordinates R I J).injective
  funext p
  simp

theorem restrictScalars_comp {D : Type*} [CommSemiring D] (τ : T →+* D) (ρ : R →+* T)
    (x : (I → R) ⊗[R] (J → R)) :
    restrictScalars (τ.comp ρ) x = restrictScalars τ (restrictScalars ρ x) := by
  apply (coordinates D I J).injective
  funext p
  simp

end NonlinearHodge.PaperGeometry.LocalFreeTensorSections
