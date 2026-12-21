import NonlinearBKNMorphism.Analysis.ComplexAnalysis.BarTransition

/-!
# Intertwiners of two flat systems over a holomorphic map

In solution frames the transformed matrix of a morphism has vanishing
Dolbeault derivative. This includes changes between distinct coordinate
charts and permits source and target systems of different ranks.
-/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault

open Filter Set
open scoped Matrix.Norms.Elementwise ContDiff ComplexConjugate Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {x : E}

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {A : E → E → Square n} {U : E → Square n}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {m : ℕ} {B : F → F → Square m} {V : F → Square m}
    {K : E → Matrix (Fin n) (Fin m) ℂ} {φ : E → F}

section Products

variable {r : ℕ}

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem matrix_mul_differentiable {f : E → Matrix (Fin n) (Fin r) ℂ}
    {g : E → Matrix (Fin r) (Fin m) ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => f y * g y) x := by
  have hm : ContDiff ℂ ∞
      (fun p : Matrix (Fin n) (Fin r) ℂ × Matrix (Fin r) (Fin m) ℂ => p.1 * p.2) :=
    (matrixProduct (m := Fin n) (n := Fin r) (l := Fin m)).isBoundedBilinearMap.contDiff
  exact ((hm.restrict_scalars ℝ).differentiable (by simp) _).comp x (hf.prodMk hg)

end Products

/-- A column family solving the frame equation has holomorphic coefficients
in any solution frame, without an invertibility requirement on the family. -/
theorem SolvesAt.columns_holomorphic (hu : SolvesAt A U univ x)
    (hk : DifferentiableAt ℝ K x)
    (he : ∀ v, barD K x v = A x v * K x) :
    DifferentiableAt ℂ (fun y => (U y)⁻¹ * K y) x := by
  let C := fun y => (U y)⁻¹ * K y
  have hc : DifferentiableAt ℝ C x := matrix_mul_differentiable
    ((matrix_inv_smooth hu.smooth hu.unit).differentiableAt (by simp)) hk
  apply differentiableAt_of_barD_eq_zero hc
  intro v
  have eq : (fun y => U y * C y) =ᶠ[𝓝 x] K := by
    filter_upwards [matrix_eventually_unit hu.smooth.continuousAt hu.unit] with y hy
    exact Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hy)
  have hd := barD_congr eq v
  have hx : U x * C x = K x := eq.self_of_nhds
  rw [barD_matrix_mul (hu.smooth.differentiableAt (by simp)) hc,hu.equation v (mem_univ _),
    he v,Matrix.mul_assoc,hx] at hd
  have hz : U x * barD C x v = 0 := add_left_cancel (hd.trans (add_zero _).symm)
  have h := congrArg (fun N : Matrix (Fin n) (Fin m) ℂ => (U x)⁻¹ * N) hz
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hu.unit),
    Matrix.mul_zero] at h
  exact h

theorem SolvesAt.intertwiner (hu : SolvesAt A U univ x) (hv : SolvesAt B V univ (φ x))
    (hφ : DifferentiableAt ℂ φ x) (hk : DifferentiableAt ℝ K x)
    (he : ∀ v, barD K x v = A x v * K x - K x * B (φ x) (fderiv ℂ φ x v)) :
    DifferentiableAt ℂ (fun y => (U y)⁻¹ * (K y * V (φ y))) x := by
  have hv' := hv.smooth.differentiableAt (by simp)
  have hd := hv'.comp x (hφ.restrictScalars ℝ)
  apply hu.columns_holomorphic (matrix_mul_differentiable hk hd)
  intro v
  rw [barD_matrix_mul hk hd,barD_comp_holomorphic hv' hφ,he v,
    hv.equation _ (mem_univ _), Function.comp_apply,
    Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc,sub_add_cancel]

theorem FrameOn.intertwiner {S : Set E} {T : Set F}
    (hu : FrameOn A U S) (hv : FrameOn B V T)
    (hφ : DifferentiableOn ℂ φ S) (hk : DifferentiableOn ℝ K S)
    (he : ∀ x ∈ S ∩ φ ⁻¹' T, ∀ v, barD K x v =
      A x v * K x - K x * B (φ x) (fderiv ℂ φ x v)) :
    DifferentiableOn ℂ (fun y => (U y)⁻¹ * (K y * V (φ y))) (S ∩ φ ⁻¹' T) := by
  intro y hy
  exact ((hu.solves hy.1).intertwiner (hv.solves hy.2)
    (hφ.differentiableAt (hu.isOpen.mem_nhds hy.1))
    (hk.differentiableAt (hu.isOpen.mem_nhds hy.1)) (he y hy)).differentiableWithinAt

end NonlinearBKNMorphism.Dolbeault
