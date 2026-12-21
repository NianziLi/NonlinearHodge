import NonlinearBKNMorphism.Geometry.Correspondence.BundleBianchi

/-!
# Change of coefficients in a family of tangent fields

For a smooth finite-dimensional family linear in its coefficient,
the bracket with a variable member splits into the bracket at the
frozen coefficient and the directional derivative of the coefficient.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open VectorField
open scoped Manifold ContDiff Topology

variable {B A X : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] [TopologicalSpace X] [ChartedSpace A X]
    [IsManifold 𝓘(ℝ,A) ∞ X]

local notation "I" => 𝓘(ℝ,A)
local notation "T" => TangentSpace I
local notation "TX" => TangentBundle I X

private theorem bracket_sum {ι : Type*} (s : Finset ι)
    (V : (y : X) → T y) (W : ι → (y : X) → T y) {x : X}
    (hw : ∀ i, ContMDiffAt I (ModelWithCorners.prod I I) ∞ (fun y => (⟨y,W i y⟩ : TX)) x) :
    mlieBracket I V (fun y => ∑ i ∈ s, W i y) x = ∑ i ∈ s, mlieBracket I V (W i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact congrFun (mlieBracket_zero_right (W := V)) x
  | insert i s hi ih =>
    have hsum : ContMDiffAt I (ModelWithCorners.prod I I) ∞
        (fun y => (⟨y,∑ j ∈ s, W j y⟩ : TX)) x :=
      ContMDiffAt.sum_section (t := W) fun j _ => hw j
    simp only [Finset.sum_insert hi]
    have e := mlieBracket_add_right (V := V) (W := W i) (W₁ := fun y => ∑ j ∈ s, W j y)
      ((hw i).mdifferentiableAt (by simp)) (hsum.mdifferentiableAt (by simp))
    exact e.trans (congrArg (mlieBracket I V (W i) x + ·) ih)

/-- Differentiate the coefficient while keeping the vector fields fixed. -/
theorem bracket_variable (V : (y : X) → T y) (W : (y : X) → B →ₗ[ℝ] T y)
    {x : X} (hw : ∀ b, ContMDiffAt I (ModelWithCorners.prod I I) ∞ (fun y => (⟨y,W y b⟩ : TX)) x)
    {u : X → B} (hu : ContMDiffAt I 𝓘(ℝ,B) ∞ u x) :
    mlieBracket I V (fun y => W y (u y)) x =
      W x (mvfderiv I u x (V x)) +
        mlieBracket I V (fun y => W y (u x)) x := by
  let e := Module.finBasis ℝ B
  let J := Fin (Module.finrank ℝ B)
  let l (j : J) := (e.coord j).toContinuousLinearMap
  let v (j : J) (y : X) := W y (e j)
  have proj (y : X) (b : B) : W y b = ∑ j : J, l j b • v j y := by
    have h := congrArg (W y) (e.sum_repr b)
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h.symm
  let p (j : J) := l j ∘ u
  have hp (j : J) : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (p j) x :=
    ((l j).contDiff.contMDiff _).comp x hu
  let U (j : J) := p j • v j
  let C (j : J) := p j x • v j
  have hU (j : J) : ContMDiffAt I (ModelWithCorners.prod I I) ∞ (fun y => (⟨y,U j y⟩ : TX)) x :=
    (hp j).smul_section (hw (e j))
  have hC (j : J) : ContMDiffAt I (ModelWithCorners.prod I I) ∞ (fun y => (⟨y,C j y⟩ : TX)) x :=
    (hw (e j)).const_smul_section
  have eu : (fun y => W y (u y)) = (fun y => ∑ j, U j y) := funext fun y => proj y _
  have ec : (fun y => W y (u x)) = (fun y => ∑ j, C j y) := funext fun y => proj y _
  rw [eu,ec,bracket_sum _ _ U hU,bracket_sum _ _ C hC,proj,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hd : mvfderiv I (p j) x (V x) = l j (mvfderiv I u x (V x)) := by
    have h := mfderiv_comp x ((l j).differentiableAt (x := u x)).mdifferentiableAt
      (hu.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,(l j).fderiv] at h
    exact DFunLike.congr_fun h (V x)
  have hv : MDifferentiableAt I (ModelWithCorners.prod I I)
      (fun y => (⟨y,v j y⟩ : TX)) x := (hw (e j)).mdifferentiableAt (by simp)
  unfold U C
  rw [mlieBracket_smul_right ((hp j).mdifferentiableAt (by simp)) hv,
    mlieBracket_const_smul_right hv,hd]

/-- Symmetric changes of the two coefficients do not alter the
bracket at their common base point. -/
theorem bracket_freeze (W : (y : X) → B →ₗ[ℝ] T y)
    {x : X} (hw : ∀ b, ContMDiffAt I (ModelWithCorners.prod I I) ∞
      (fun y => (⟨y,W y b⟩ : TX)) x)
    {u v : X → B} (hu : ContMDiffAt I 𝓘(ℝ,B) ∞ u x)
    (hv : ContMDiffAt I 𝓘(ℝ,B) ∞ v x)
    (h : mvfderiv I v x (W x (u x)) = mvfderiv I u x (W x (v x))) :
    mlieBracket I (fun y => W y (u y)) (fun y => W y (v y)) x =
      mlieBracket I (fun y => W y (u x)) (fun y => W y (v x)) x := by
  rw [bracket_variable _ W hw hv,mlieBracket_swap_apply (V := fun y => W y (u y)),
    bracket_variable _ W hw hu, h,
    mlieBracket_swap_apply (V := fun y => W y (v x))]
  abel

end NonlinearBKNMorphism.Coupling.Global
