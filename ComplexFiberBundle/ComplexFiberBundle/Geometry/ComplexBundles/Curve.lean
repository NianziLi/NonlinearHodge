import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Curvature on a complex curve

Li–Sheng, arXiv:2602.13838v3, Definition 1.1 and the proof of Corollary 3.22.
The curvature of a holomorphic connection at a point lies in the space of
vertical-tangent-valued alternating bilinear forms on the base tangent space.
Here we prove the dimension argument for this tensor, with an arbitrary
target space and without choosing a coordinate or a basis.
-/

namespace NonlinearHodge.PaperGeometry

/-- A vector-valued alternating two-form on a complex line vanishes.
The vertical space may have arbitrary dimension. -/
theorem twoForm_eq_zero_on_complex_line
    {T V : Type*} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    [AddCommGroup V] [Module ℂ V] (hdim : Module.finrank ℂ T = 1)
    (F : AlternatingMap ℂ T V (Fin 2)) : F = 0 := by
  apply AlternatingMap.ext
  intro v
  change F v = 0
  apply F.map_linearDependent
  intro independent
  have impossible : 2 ≤ 1 := by
    simpa only [Fintype.card_fin, hdim] using independent.fintype_card_le_finrank
  exact (by decide : ¬ (2 ≤ 1)) impossible

/-- For a fibration over a curve, each curvature tensor acts on the tangent
space at the image of the point in the base and takes values in the vertical
space at the point in the total space. Once the tensors have this type,
the entire family is zero. -/
theorem curvature_eq_zero_over_curve
    {S X : Type*} (f : X → S)
    (T : S → Type*) (V : X → Type*)
    [∀ s, AddCommGroup (T s)] [∀ s, Module ℂ (T s)]
    [∀ s, FiniteDimensional ℂ (T s)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    (hdim : ∀ s, Module.finrank ℂ (T s) = 1)
    (F : (x : X) → AlternatingMap ℂ (T (f x)) (V x) (Fin 2)) : F = 0 := by
  funext x
  exact twoForm_eq_zero_on_complex_line (hdim (f x)) (F x)

end NonlinearHodge.PaperGeometry
