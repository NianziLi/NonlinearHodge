import ComplexFiberBundle.Geometry.HodgeVariation.OrdinaryHolomorphicSection

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The differential intertwines the two given fields of endomorphisms. -/
def Respects (J : X → X → X) (K : Y → Y → Y) (f : X → Y) (x : X) : Prop :=
  ContDiffAt ℝ ∞ f x ∧ ∀ v, fderiv ℝ f x (J x v) = K (f x) (fderiv ℝ f x v)

namespace Respects

variable {J : X → X → X} {K : Y → Y → Y} {H : Z → Z → Z}
    {f : X → Y} {g : Y → Z} {x : X}

theorem comp (hg : Respects K H g (f x)) (hf : Respects J K f x) :
    Respects J H (g ∘ f) x := by
  refine ⟨hg.1.comp x hf.1, ?_⟩
  intro v
  rw [fderiv_comp x (hg.1.differentiableAt (by simp)) (hf.1.differentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply, hf.2, hg.2, Function.comp_apply]

theorem leftInverse (e : OpenPartialHomeomorph X Y) (hx : x ∈ e.source)
    (he : ContDiffAt ℝ ∞ e x) (hi : ContDiffAt ℝ ∞ e.symm (e x)) :
    Function.LeftInverse (fderiv ℝ e.symm (e x)) (fderiv ℝ e x) := by
  have h : e.symm ∘ e =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with z hz using e.left_inv hz
  have d := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (hi.differentiableAt (by simp)) (he.differentiableAt (by simp)),
    fderiv_id] at d
  exact fun v => DFunLike.congr_fun d v

theorem rightInverse (e : OpenPartialHomeomorph X Y) (hx : x ∈ e.source)
    (he : ContDiffAt ℝ ∞ e x) (hi : ContDiffAt ℝ ∞ e.symm (e x)) :
    Function.RightInverse (fderiv ℝ e.symm (e x)) (fderiv ℝ e x) := by
  have h := leftInverse e.symm (e.map_source hx) hi
    (by rw [e.left_inv hx]; exact he)
  rw [e.left_inv hx] at h
  exact h

theorem inv (e : OpenPartialHomeomorph X Y) (hx : x ∈ e.source)
    (he : Respects J K e x) (hi : ContDiffAt ℝ ∞ e.symm (e x)) :
    Respects K J e.symm (e x) := by
  refine ⟨hi, ?_⟩
  intro v
  have h := rightInverse e hx he.1 hi
  apply (leftInverse e hx he.1 hi).injective
  rw [e.left_inv hx, he.2, h _, h _]

theorem complex {m n : ℕ} {q : (Fin m → ℂ) → (Fin n → ℂ)} {z : Fin m → ℂ}
    (hq : Respects (fun _ v => Complex.I • v) (fun _ v => Complex.I • v) q z) :
    DifferentiableAt ℂ q z ∧ ∀ v, fderiv ℂ q z v = fderiv ℝ q z v := by
  let L := fderiv ℝ q z
  have hi (v) : L (Complex.I • v) = Complex.I • L v := hq.2 v
  let M : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ) := {
    toFun := L
    map_add' := map_add L
    map_smul' := by
      intro c v
      change L (c • v) = c • L v
      rw [← Complex.re_add_im c]
      simp only [add_smul, mul_smul, Complex.coe_smul, map_add, map_smul, hi]
    cont := L.continuous }
  have hM := hasFDerivAt_of_restrictScalars ℝ (f' := M)
    (hq.1.differentiableAt (by simp)).hasFDerivAt rfl
  exact ⟨hM.differentiableAt, fun v => DFunLike.congr_fun hM.fderiv v⟩

end Respects

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
