import ComplexFiberBundle.Geometry.HodgeVariation.ComplexOrientationOfMarks
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

/-- The real differential in the two coordinate directions, composed with L. -/
theorem area_image (L : Plane →L[ℝ] Plane) (u v : Plane) :
    signedArea (L u,L v) = jacobian L * signedArea (u,v) := by
  have col (z : Plane) : L z = z.1 • L axisX + z.2 • L axisY := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg L (by ext <;> simp [axisX,axisY])
  rw [col u, col v]
  simp only [signedArea,jacobian,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  ring

theorem invertible (L : Plane →L[ℝ] Plane) (h : 0 < jacobian L) :
    Function.Injective L := by
  intro u v hu
  have hz : L (u - v) = 0 := by rw [map_sub,hu,sub_self]
  have h₁ := area_image L (u-v) axisY
  have h₂ := area_image L axisX (u-v)
  rw [hz] at h₁ h₂
  simp [signedArea,axisX,axisY,h.ne'] at h₁ h₂
  exact sub_eq_zero.mp (Prod.ext h₁ h₂)

/-- Smooth orientation-preserving germ in real coordinates. -/
structure DirectAt (f : Plane → Plane) (x : Plane) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  pos : PositiveAt f x

variable {f g : Plane → Plane} {x : Plane}

theorem DirectAt.comp (hg : DirectAt g (f x)) (hf : DirectAt f x) :
    DirectAt (g ∘ f) x := by
  obtain ⟨L,dL,pL⟩ := hf.pos
  obtain ⟨K,dK,pK⟩ := hg.pos
  refine ⟨hg.smooth.comp _ hf.smooth, K.comp L, dK.comp _ dL, ?_⟩
  change 0 < signedArea (K (L axisX),K (L axisY))
  rw [area_image]
  exact mul_pos pK pL

theorem DirectAt.congr (hf : DirectAt f x) (he : g =ᶠ[𝓝 x] f) :
    DirectAt g x := by
  obtain ⟨L,dL,pL⟩ := hf.pos
  exact ⟨hf.smooth.congr_of_eventuallyEq he,L,dL.congr_of_eventuallyEq he,pL⟩

theorem DirectAt.area_pos (hf : DirectAt f x) : 0 < signedArea (columns f x) := by
  obtain ⟨L,dL,pL⟩ := hf.pos
  unfold columns
  rw [dL.fderiv]
  exact pL

theorem DirectAt.inverse {e : OpenPartialHomeomorph Plane Plane}
    (hx : x ∈ e.source) (he : DirectAt e x) :
    ContDiffAt ℝ ∞ e.symm (e x) := by
  obtain ⟨L,dL,pL⟩ := he.pos
  have hi : Function.Injective L.toLinearMap := invertible L pL
  let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  apply e.contDiffAt_symm (f₀' := E) (e.map_source hx)
  · rw [e.left_inv hx]
    exact dL
  · rw [e.left_inv hx]
    exact he.smooth

abbrev coords := Complex.equivRealProdCLM

theorem analytic_direct {u v : ℂ → ℂ} {z : ℂ} (hu : AnalyticAt ℂ u z)
    (hv : AnalyticAt ℂ v (u z)) (hi : v ∘ u =ᶠ[𝓝 z] id) :
    DirectAt (coords ∘ u ∘ coords.symm) (coords z) := by
  have du := hu.differentiableAt.hasDerivAt
  have hn : deriv u z ≠ 0 := by
    have he := (hv.differentiableAt.hasDerivAt.comp z du).unique
      ((hasDerivAt_id z).congr_of_eventuallyEq hi)
    intro h
    simp [h] at he
  have dc : ContDiffAt ℝ ∞ u (coords.symm (coords z)) := by
    rw [coords.symm_apply_apply]
    exact hu.contDiffAt.restrict_scalars ℝ
  have dg : HasDerivAt u (deriv u z) (coords.symm (coords z)) := by
    rw [coords.symm_apply_apply]
    exact du
  refine ⟨coords.contDiff.contDiffAt.comp _ (dc.comp _ coords.symm.contDiff.contDiffAt),
    _,coords.hasFDerivAt.comp _ ((dg.hasFDerivAt.restrictScalars ℝ).comp _
      coords.symm.hasFDerivAt),?_⟩
  change 0 < area (1 * deriv u z) (Complex.I * deriv u z)
  rw [area_mul]
  exact mul_pos (Complex.normSq_pos.mpr hn) (by simp [area])

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark

end
