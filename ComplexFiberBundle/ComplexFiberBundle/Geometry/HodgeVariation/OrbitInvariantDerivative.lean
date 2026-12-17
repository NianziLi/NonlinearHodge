import ComplexFiberBundle.Geometry.HodgeVariation.JetRows
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet

variable {ι Z α : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [Fintype α] {W : α → Set ℂ} {μ : ∀ a, Measure (W a)} {n : ℕ}

theorem Rows.unique {i : α → ι} {l : α → (ℂ × Z) × Z →L[ℂ] ℂ}
    {y z : JetSpace μ n} {f : ι → ℂ → (ℂ × Z) × Z}
    (h : Rows i l y f) (h' : Rows i l z f) : y = z := by
  ext a r
  filter_upwards [h a r,h' a r] with x hx hx'
  exact hx.trans hx'.symm

variable {B E V : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem invariant_derivative {Y : B → E} {b : B} (hy : DifferentiableAt ℝ Y b)
    (h₀ : Y b = 0) {s : Set E} (hs : ∀ᶠ t in 𝓝 b, Y t ∈ s)
    {f : E → V} {D : E →L[ℂ] V} (hf : HasFDerivWithinAt f D s 0)
    (horb : ∀ v, ∃ c : ℝ → E, c 0 = 0 ∧ DifferentiableAt ℝ c 0 ∧
      (∀ᶠ t in 𝓝 0, c t ∈ s ∧ f (c t) = f 0) ∧
      fderiv ℝ c 0 1 = Complex.I • fderiv ℝ Y b v - fderiv ℝ Y b (Complex.I • v)) :
    DifferentiableAt ℂ (f ∘ Y) b := by
  have hr := hf.restrictScalars ℝ
  have hY := hr.comp_hasFDerivAt_of_eq b hy.hasFDerivAt hs h₀.symm
  have rot (v : B) : fderiv ℝ (f ∘ Y) b (Complex.I • v) =
      Complex.I • fderiv ℝ (f ∘ Y) b v := by
    obtain ⟨c,hc,dc,he,hd⟩ := horb v
    have hdc := hr.comp_hasFDerivAt_of_eq 0 dc.hasFDerivAt
      (he.mono fun _ h => h.1) hc.symm
    have hz : D (fderiv ℝ c 0 1) = 0 :=
      DFunLike.congr_fun (hdc.unique ((hasFDerivAt_const (𝕜 := ℝ) (f 0) (0 : ℝ)).congr_of_eventuallyEq
        (he.mono fun _ h => h.2))) 1
    rw [hd,map_sub,map_smul] at hz
    rw [hY.fderiv]
    exact (sub_eq_zero.mp hz).symm
  let L : B →L[ℂ] V := {
    toFun := fderiv ℝ (f ∘ Y) b
    map_add' := map_add _
    map_smul' := by
      intro z v
      change fderiv ℝ (f ∘ Y) b (z • v) = z • fderiv ℝ (f ∘ Y) b v
      have coe (r : ℝ) (x : B) : (r : ℂ) • x = r • x :=
        IsScalarTower.algebraMap_smul ℂ r x
      have coe' (r : ℝ) (x : V) : (r : ℂ) • x = r • x :=
        IsScalarTower.algebraMap_smul ℂ r x
      rw [← Complex.re_add_im z,add_smul,add_smul,mul_smul,mul_smul,
        coe,coe,coe',coe',map_add,map_smul,map_smul,rot]
    cont := (fderiv ℝ (f ∘ Y) b).continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := L) hY.differentiableAt.hasFDerivAt rfl).differentiableAt

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
end
