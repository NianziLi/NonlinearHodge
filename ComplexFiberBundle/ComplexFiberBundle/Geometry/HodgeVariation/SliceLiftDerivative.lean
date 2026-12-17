import ComplexFiberBundle.Geometry.HodgeVariation.SliceLocalProduct
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {X : Type*} {O : Set E} {R : E → X → Prop} {q : X}
    {B H : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {b : B} {Y : B → E}

omit [CompleteSpace E] in
theorem differentiable_of_defect (hy : DifferentiableAt ℝ Y b) (h₀ : Y b = 0)
    (hD : ∀ v, Complex.I • fderiv ℝ Y b v - fderiv ℝ Y b (Complex.I • v) ∈ O)
    {p : E → H} (hp : DifferentiableAt ℂ p 0)
    (hk : ∀ y ∈ O, fderiv ℂ p 0 y = 0) :
    DifferentiableAt ℂ (p ∘ Y) b := by
  have hd : HasFDerivAt p (fderiv ℂ p 0) (Y b) := by rw [h₀]; exact hp.hasFDerivAt
  let L := ((fderiv ℂ p 0).restrictScalars ℝ).comp (fderiv ℝ Y b)
  have dL : HasFDerivAt (p ∘ Y) L b := (hd.restrictScalars ℝ).comp b hy.hasFDerivAt
  have hi (v : B) : L (Complex.I • v) = Complex.I • L v := by
    have he := hk _ (hD v)
    rw [map_sub,map_smul] at he
    exact (sub_eq_zero.mp he).symm
  let M : B →L[ℂ] H := {
    toFun := L
    map_add' := map_add L
    map_smul' := by
      intro z v
      change L (z • v) = z • L v
      rw [← Complex.re_add_im z]
      simp only [add_smul,mul_smul,Complex.coe_smul,map_add,map_smul,hi]
    cont := L.continuous }
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := M) dL rfl).differentiableAt

/-- Lift the classifying map near a point to the slice at that point.
This gives its complex derivative there even at a finite stabilizer. -/
theorem LocalProduct.lifted_derivative (P : LocalProduct O R q)
    (ho : ∀ y ∈ O, Complex.I • y ∈ O) (hy : DifferentiableAt ℝ Y b) (h₀ : Y b = 0)
    (hD : ∀ v, Complex.I • fderiv ℝ Y b v - fderiv ℝ Y b (Complex.I • v) ∈ O)
    {w : B → X} (hw : ∀ᶠ t in 𝓝 b, R (Y t) (w t)) :
    ∃ z : B → Fin P.d → ℂ, z b = 0 ∧ DifferentiableAt ℂ z b ∧
      ∀ᶠ t in 𝓝 b, P.label (z t) = w t := by
  obtain ⟨p,hp,hd,hl,hk⟩ := P.lift ho
  have hY : Tendsto Y (𝓝 b) (𝓝 0) := by
    simpa only [ContinuousAt,h₀] using hy.continuousAt
  refine ⟨p ∘ Y,by simp [hp,h₀],differentiable_of_defect hy h₀ hD hd hk,?_⟩
  filter_upwards [hw,hY.eventually hl] with t ht hm
  exact hm _ ht

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
