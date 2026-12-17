import ComplexFiberBundle.Geometry.HodgeVariation.RelativeCoordinates
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic
import ComplexFiberBundle.Geometry.HodgeVariation.FamilyNijenhuis

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

open NonlinearHodge.PaperGeometry.MultiComplexRegularity

omit [FiniteDimensional ℂ W] in
theorem differentiable_intertwines {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : W → F} {x : W}
    (h : DifferentiableAt ℝ f x)
    (hi : ∀ v, fderiv ℝ f x (Complex.I • v) = Complex.I • fderiv ℝ f x v) :
    DifferentiableAt ℂ f x := by
  let A := fderiv ℝ f x
  have hm (z : ℂ) (v : W) : A (z • v) = z • A v := by
    have he : z • v = z.re • v + z.im • (Complex.I • v) := by
      rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,Complex.re_add_im]
    rw [he,map_add,map_smul,map_smul,show A (Complex.I • v) = Complex.I • A v from hi v]
    rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,Complex.re_add_im]
  let B : W →L[ℂ] F := {
    toFun := A
    map_add' := map_add A
    map_smul' := hm
    cont := A.continuous }
  exact (differentiableAt_iff_restrictScalars ℝ h).mpr ⟨B,rfl⟩

theorem analytic_near {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : W → F} {x : W} (h : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z) :
    AnalyticAt ℂ f x := by
  let _ := FiniteDimensional.completeSpace ℂ F
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp h
  exact differentiableOn_analyticOnNhd ho
    (show DifferentiableOn ℂ f U from fun z hz => (hU hz).differentiableWithinAt) x hx

omit [FiniteDimensional ℂ W] in
theorem inverse_intertwines {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {J : A →L[ℝ] A} {p : A} (C : OpenPartialHomeomorph A W)
    (hp : p ∈ C.source) (hf : ContDiffAt ℝ ∞ C p) (hg : ContDiffAt ℝ ∞ C.symm (C p))
    (hc : ∀ v, fderiv ℝ C p (J v) = Complex.I • fderiv ℝ C p v)
    (v : W) :
    fderiv ℝ C.symm (C p) (Complex.I • v) = J (fderiv ℝ C.symm (C p) v) := by
  have h₁ : fderiv ℝ C p (fderiv ℝ C.symm (C p) v) = v := by
    have hi : ContDiffAt ℝ ∞ C (C.symm (C p)) := by rwa [C.left_inv hp]
    have he := relative_chain_inverse C.symm (C.map_source hp) hg hi v
    rw [C.left_inv hp] at he
    exact he
  have h₂ := relative_chain_inverse C hp hf hg (J (fderiv ℝ C.symm (C p) v))
  rwa [hc,h₁] at h₂

omit [FiniteDimensional ℂ W] in
/-- The transition between two charts intertwining compatible almost
complex structures is complex differentiable at their common point. -/
theorem relative_transition {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {J K : A →L[ℝ] A} {u : A → A} {x : A}
    (C D : OpenPartialHomeomorph A W)
    (hx : x ∈ C.source) (hf : ContDiffAt ℝ ∞ C x)
    (hg : ContDiffAt ℝ ∞ C.symm (C x)) (hd : ContDiffAt ℝ ∞ D (u x))
    (hs : DifferentiableAt ℝ u x)
    (hc : ∀ v, fderiv ℝ C x (J v) = Complex.I • fderiv ℝ C x v)
    (he : ∀ v, fderiv ℝ D (u x) (K v) = Complex.I • fderiv ℝ D (u x) v)
    (ht : ∀ v, fderiv ℝ u x (J v) = K (fderiv ℝ u x v)) :
    DifferentiableAt ℂ (D ∘ u ∘ C.symm) (C x) := by
  have h := (hd.differentiableAt (by simp)).hasFDerivAt.comp x hs.hasFDerivAt
  have h' : HasFDerivAt (D ∘ u)
      ((fderiv ℝ D (u x)).comp (fderiv ℝ u x)) (C.symm (C x)) := by
    rw [C.left_inv hx]
    exact h
  have h'' := h'.comp (C x) (hg.differentiableAt (by simp)).hasFDerivAt
  apply differentiable_intertwines h''.differentiableAt
  intro v
  rw [h''.fderiv]
  simp only [ContinuousLinearMap.comp_apply,inverse_intertwines C hx hf hg hc,ht,he]

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
