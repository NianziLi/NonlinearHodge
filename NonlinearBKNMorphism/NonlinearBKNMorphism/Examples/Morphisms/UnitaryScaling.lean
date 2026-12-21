import NonlinearBKNMorphism.Examples.Morphisms.Scaling
import NonlinearBKNMorphism.Geometry.Graphs.Unitary

/-!
# The product Hermitian metrics in the scaling example

The same standard metrics and the same orthonormal source frame work
for every scaling, including the zero and non-isometric scalings.
-/

open scoped Manifold
open NzLean.DifferentialGeometry.Bundle214

namespace NonlinearBKNMorphism.Graphs

noncomputable section

/-- Pull back a Hermitian form by a real isomorphism intertwining J and i. -/
def Hermitian.pullback {T D : Type*} [AddCommGroup T] [Module ℝ T]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    {J : T →ₗ[ℝ] T} (e : T ≃ₗ[ℝ] D) (he : ∀ v, e (J v) = Complex.I • e v) :
    Hermitian T J where
  form :=
    { toFun := fun a =>
        { toFun := fun b => inner ℂ (e a) (e b)
          map_add' := by intros; rw [map_add, inner_add_right]
          map_smul' := by intros; rw [map_smul, inner_smul_right_eq_smul]; rfl }
      map_add' := by
        intro a b
        ext1 c
        exact (congrArg (fun z => inner ℂ z (e c)) (map_add e a b)).trans
          (inner_add_left _ _ _)
      map_smul' := by
        intro r a
        ext1 c
        change inner ℂ (e (r • a)) (e c) = r • inner ℂ (e a) (e c)
        rw [map_smul, inner_smul_left_eq_smul] }
  linear_I := by
    intro a b
    change inner ℂ (e a) (e (J b)) = Complex.I * inner ℂ (e a) (e b)
    rw [he, inner_smul_right]
  symm := fun a b => (inner_conj_symm (𝕜 := ℂ) (e a) (e b)).symm
  pos := fun a h => (re_inner_self_pos (𝕜 := ℂ)).mpr (e.map_ne_zero_iff.mpr h)

namespace Line

def sourceCoord (x : Plane) : RealT ℂ ℂ x ≃ₗ[ℝ] Hilbert :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toLinearEquiv.trans
    (WithLp.linearEquiv 2 ℝ Plane).symm

def metrics : GraphMetric bundle bundle total where
  source x := Hermitian.pullback (sourceCoord x) (fun _ => rfl)
  first x := Hermitian.pullback (coord x) (fun _ => rfl)
  second x := Hermitian.pullback (coord x) (fun _ => rfl)

theorem chart_unitary (c : ℂ) : (chart c).IsUnitaryFor metrics := by
  constructor
  · intro x i j
    change inner ℂ ((WithLp.linearEquiv 2 ℝ Plane).symm (localFrame i))
      ((WithLp.linearEquiv 2 ℝ Plane).symm (localFrame j)) = _
    rw [WithLp.prod_inner_apply]
    fin_cases i <;> fin_cases j <;> simp [localFrame]
  · intro x a b
    rfl

theorem chart_dimension (c : ℂ) (x : Plane) :
    Module.finrank ℝ ℂ + Module.finrank ℝ ℂ = 2 * 2 :=
  (chart c).real_dimension ⟨metrics,chart_unitary c⟩ x

end Line
end
end NonlinearBKNMorphism.Graphs
