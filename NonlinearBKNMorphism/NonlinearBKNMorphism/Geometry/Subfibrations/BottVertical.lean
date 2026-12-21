import NonlinearBKNMorphism.Geometry.Subfibrations.BottDerivative

/-!
A constant linear constraint on the source tangent space, such as a
projection kernel, is preserved by the projected bracket. The moving
coefficient is recovered from pointwise membership using full rank.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
open NonlinearHodge.PaperGeometry.ComplexConnections
open VectorField

namespace NonlinearBKNMorphism.Subfibrations.Bott

universe u
variable {R L : Type u} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {U : R → L} {Y H : L → L} {A B b : R → R} {x w : R}

variable [NormedSpace ℂ R] [IsScalarTower ℝ ℂ R]
    {J : L → L →L[ℝ] L}
    {S : Type u} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedSpace ℂ S] [IsScalarTower ℝ ℂ S]
    {p : R →L[ℂ] S}

local notation "ii" => Complex.I

theorem mixed_vertical (hb : DifferentiableAt ℝ b x)
    (hv : ∀ᶠ t in 𝓝 x, p (b t) = 0) (w : R) : p (mixed b x w) = 0 := by
  have he : p.restrictScalars ℝ ∘ b =ᶠ[𝓝 x] (fun _ => 0) := hv
  have hz (v : R) : p (fderiv ℝ b x v) = 0 := by
    have hd := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (p.restrictScalars ℝ).differentiableAt hb,
      (p.restrictScalars ℝ).fderiv,fderiv_const_apply] at hd
    exact DFunLike.congr_fun hd v
  have ha (v : R) : p ((2 : ℝ)⁻¹ • v) = (2 : ℝ)⁻¹ • p v :=
    map_smul (p.restrictScalars ℝ) _ _
  unfold mixed
  rw [ha,map_add,map_smul,hz,hz,smul_zero,add_zero,smul_zero]

theorem vertical [FiniteDimensional ℝ R] [FiniteDimensional ℝ L]
    (hu : ContDiffAt ℝ 2 U x)
    (hi : ∀ᶠ y in 𝓝 x, Function.Injective (fderiv ℝ U y))
    (hj : DifferentiableAt ℝ J (U x)) (hsq : ∀ a, J (U x) (J (U x) a) = -a)
    (hp : ∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ U y (ii • v) = J (U y) (fderiv ℝ U y v))
    {Z W : R → L} (hz : DifferentiableAt ℝ Z x)
    (ht : ∀ᶠ y in 𝓝 x, ∃ v, p v = 0 ∧ fderiv ℝ U y v = Z y ∧
      fderiv ℝ U y (-(ii • v)) = W y) (w : R) :
    ∃ v, p v = 0 ∧ ∀ Y H : L → L,
      DifferentiableAt ℝ Y (U x) → fderiv ℝ U x w = Y (U x) →
      (∀ᶠ z in 𝓝 (U x), H z = J z (Y z)) →
      projected U (J (U x)) Y H Z W x w (ii • w) = fderiv ℝ U x v := by
  have he : ∀ᶠ y in 𝓝 x, Z y ∈ (fderiv ℝ U y).range := by
    filter_upwards [ht] with y hy
    obtain ⟨v,_,hv,_⟩ := hy
    exact ⟨v,hv⟩
  obtain ⟨c,hc,h⟩ := moving_coefficients
    ((hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
    hi.self_of_nhds hz he
  have h' : ∀ᶠ y in 𝓝 x, p (c y) = 0 ∧ pushed U (imag c) y = W y := by
    filter_upwards [ht,h,hi] with y hy h₁ h₂
    obtain ⟨v,hv,he,hf⟩ := hy
    obtain rfl := h₂ (he.trans h₁.symm)
    exact ⟨hv,hf⟩
  refine ⟨mixed c x w,mixed_vertical hc (h'.mono fun _ h => h.1) w,?_⟩
  intro Y H hY hw hH
  have h₁ : Z =ᶠ[𝓝 x] pushed U c := (show pushed U c =ᶠ[𝓝 x] Z from h).symm
  have h₂ : W =ᶠ[𝓝 x] pushed U (imag c) := (show pushed U (imag c) =ᶠ[𝓝 x] W from
    h'.mono fun _ h => h.2).symm
  refine Eq.trans ?_ (projected_pushed hu hj hsq hY hw hH hp hc)
  unfold projected along
  rw [h₁.fderiv_eq,h₂.fderiv_eq,h₁.eq_of_nhds,h₂.eq_of_nhds]

end NonlinearBKNMorphism.Subfibrations.Bott
