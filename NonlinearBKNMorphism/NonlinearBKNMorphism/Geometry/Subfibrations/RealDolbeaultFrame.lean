import NonlinearBKNMorphism.Geometry.Subfibrations.RelativeFrame
import NonlinearBKNMorphism.Geometry.Subfibrations.AdaptedMatrix
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative

/-!
Invariance under the induced Dolbeault operator for arbitrary local
sections of the relative tangent image, including moving coefficients.
Differentiability of the coefficients follows from full column rank.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.LocalDolbeault
open NonlinearBKNMorphism.Linearization

namespace NonlinearBKNMorphism.Subfibrations

universe u
variable {A B V R : Type u}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    {p : A →L[ℂ] B} {Γ : B × V → V} {u Z : A → V} {x : A}

omit [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
theorem moving_coefficients [FiniteDimensional ℝ R] [FiniteDimensional ℝ V]
    {L : A → R →L[ℝ] V} (hL : DifferentiableAt ℝ L x) (hi : Function.Injective (L x))
    (hZ : DifferentiableAt ℝ Z x) (h : ∀ᶠ y in 𝓝 x, Z y ∈ (L y).range) :
    ∃ a : A → R, DifferentiableAt ℝ a x ∧ ∀ᶠ y in 𝓝 x, L y (a y) = Z y := by
  let _ := FiniteDimensional.completeSpace ℝ R
  obtain ⟨q,hq⟩ := Adapted.choose_split _ hi
  let M (y : A) := q.comp (L y)
  have hM : DifferentiableAt ℝ M x := (differentiableAt_const q).clm_comp hL
  have inv : (M x).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ R,ContinuousLinearMap.ext fun v => (hq v).symm⟩
  have hN : DifferentiableAt ℝ (fun y => (M y).inverse) x :=
    ((inv.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero).comp x hM
  refine ⟨fun y => (M y).inverse (q (Z y)),hN.clm_apply (q.differentiableAt.comp x hZ),?_⟩
  filter_upwards [hM.continuousAt.eventually inv.eventually_nhds,h] with y hy hz
  obtain ⟨v,hv⟩ := hz
  exact (congrArg (L y) (hy.inverse_apply_eq.mpr (congrArg q hv.symm))).trans hv

variable [NormedSpace ℂ R] [IsScalarTower ℝ ℂ R]

omit [IsScalarTower ℝ ℂ A] in
private theorem moving_delta {L : A → R →L[ℝ] V} {a : A → R}
    (hL : DifferentiableAt ℝ L x) (ha : DifferentiableAt ℝ a x)
    (hI : ∀ v, L x (Complex.I • v) = Complex.I • L x v) (w : A) :
    delta false (fun y => L y (a y)) x w =
      L x (delta false a x w) + delta false (fun y => L y (a x)) x w := by
  let K : R →ₗ[ℂ] V := {
    toFun := L x
    map_add' := map_add (L x)
    map_smul' := by
      intro z v
      change L x (z • v) = z • L x v
      rw [complex_smul_split z v,map_add,map_smul,map_smul,hI,complex_smul_split z] }
  have h₁ := hL.hasFDerivAt.clm_apply ha.hasFDerivAt
  have h₂ := hL.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (a x) x)
  have h (v : A) : fderiv ℝ (fun y => L y (a y)) x v =
      L x (fderiv ℝ a x v) + fderiv ℝ (fun y => L y (a x)) x v := by
    rw [h₁.fderiv,h₂.fderiv]
    simp
  unfold delta
  rw [h,h,splitC_add]
  exact congrArg (· + _) (splitC_map K false _ _)

/-- The full relative tangent image in the adapted fiber chart. -/
def verticalMatrix (p : A →L[ℂ] B) (u : A → V) (y : A) : p.ker →L[ℝ] V :=
  (fderiv ℝ u y).comp (p.ker.subtypeL.restrictScalars ℝ)

/-- Pseudo-holomorphicity implies invariance of every differentiable
section with values in the relative tangent image. -/
theorem relativeSection_dbar [FiniteDimensional ℝ A] [FiniteDimensional ℝ V]
    (hu : ContDiffAt ℝ 2 u x) (hg : DifferentiableAt ℝ Γ (p x,u x))
    (hI : ∀ᶠ y in 𝓝 x, ∀ v, p v = 0 →
      fderiv ℝ u y (Complex.I • v) = Complex.I • fderiv ℝ u y v)
    (hi : Function.Injective (verticalMatrix p u x))
    {w : A} (hp : ∀ᶠ y in 𝓝 x, delta false u y w = Γ (p y, u y))
    (hZ : DifferentiableAt ℝ Z x)
    (ht : ∀ᶠ y in 𝓝 x, Z y ∈ (verticalMatrix p u y).range) :
    verticalDbar p Γ u Z x w ∈ (verticalMatrix p u x).range := by
  let L := verticalMatrix p u
  have hL : DifferentiableAt ℝ L x :=
    ((hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).clm_comp
      (differentiableAt_const _)
  let _ : FiniteDimensional ℝ p.ker := FiniteDimensional.of_injective
    (p.ker.subtypeL.restrictScalars ℝ).toLinearMap (fun _ _ he => Subtype.ext he)
  obtain ⟨a,ha,he⟩ := moving_coefficients hL hi hZ ht
  let v := a x
  have he' : (fun y => L y (a y)) =ᶠ[𝓝 x] Z := he
  have hf : (fun y => delta true u y v.val) =ᶠ[𝓝 x] (fun y => L y (a x)) :=
    hI.mono fun _ hy => vertical_differential (hy v.val v.property)
  have hl : ∀ b, L x (Complex.I • b) = Complex.I • L x b :=
    fun b => hI.self_of_nhds b.val b.property
  have hm := moving_delta hL ha hl w
  have hz := relativeFrame_dbar hu hg v.property (hI.self_of_nhds v.val v.property) hp
  have hd : delta false Z x w = L x (delta false a x w) +
      delta false (fun y => delta true u y v.val) x w := by
    unfold delta at hm hf ⊢
    rw [← he'.fderiv_eq,hf.fderiv_eq]
    exact hm
  refine ⟨delta false a x w,?_⟩
  unfold verticalDbar at hz ⊢
  dsimp only at hz
  rw [hf.eq_of_nhds,he'.eq_of_nhds] at hz
  rw [hd,sub_eq_zero.mp hz,add_sub_cancel_right]
  rfl

end NonlinearBKNMorphism.Subfibrations
