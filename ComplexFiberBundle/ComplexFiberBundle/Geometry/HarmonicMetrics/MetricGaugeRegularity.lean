import ComplexFiberBundle.Geometry.KahlerFibrations.FiberKahlerDescent
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Smooth dependence of a fiberwise metric on a real base parameter -/

noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold
namespace NonlinearHodge.PaperGeometry.SuspendedMetric

section Euclidean

variable {B D : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D]

/-- The derivative of a holomorphic fiber chart in a smooth real family is
the vertical part of the joint real derivative. -/
theorem vertical_derivative {a : B × D → D} {b : B} {z : D}
    (ha : DifferentiableAt ℝ a (b,z))
    (hhol : DifferentiableAt ℂ (fun y => a (b,y)) z) (u : D) :
    fderiv ℂ (fun y => a (b,y)) z u = fderiv ℝ a (b,z) (0,u) := by
  have h := (ha.hasFDerivAt.comp z (hasFDerivAt_prodMk_right b z)).fderiv
  change fderiv ℝ (fun y => a (b,y)) z = _ at h
  rw [hhol.fderiv_restrictScalars ℝ] at h
  exact congrArg (fun L : D →L[ℝ] D => L u) h

omit [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D] in
/-- In a jointly smooth family of changes of fiber coordinates, the
coefficients of a smooth reference tensor and its two transformed vectors
depend smoothly on both the base and the fiber coordinate. -/
theorem smooth_family_in_gauge {a : B × D → D} {form : D × (D × D) → ℂ}
    {p : B × D} (ha : ContDiffAt ℝ ∞ a p) (u v : D)
    (hf : ContDiffAt ℝ ∞ form (a p, fderiv ℝ a p (0,u), fderiv ℝ a p (0,v))) :
    ContDiffAt ℝ ∞ (fun q => form (a q, fderiv ℝ a q (0,u), fderiv ℝ a q (0,v))) p := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ a) p := ha.fderiv_right (by simp)
  exact hf.comp p (ha.prodMk ((hd.clm_apply contDiffAt_const).prodMk (hd.clm_apply contDiffAt_const)))

end Euclidean

universe u
variable {G Γ E : Type u} [Group G] [Group Γ] [MulAction Γ E]
variable (Y : ComplexManifold.{u}) [MulAction G Y.carrier]
  (hol : ∀ g : G, MDifferentiable (𝓘(ℂ,Y.model)) (𝓘(ℂ,Y.model)) (fun y : Y.carrier => (g • y : Y.carrier)))
local notation "J" => 𝓘(ℂ,Y.model)
local instance : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model

/-- Comparison of a pulled-back form in two overlapping fiber charts.
The coordinate change is used only as a germ. -/
theorem coefficient_change_chart (form : Tensor Y) (g : G)
    (φ ψ : Y.model → Y.carrier) {a : Y.model → Y.model} (z u v : Y.model)
    (hφ : MDifferentiableAt J J φ z) (ha : DifferentiableAt ℂ a z)
    (hψ : MDifferentiableAt J J ψ (a z))
    (compat : (fun y : Y.carrier => g⁻¹ • y) ∘ φ =ᶠ[𝓝 z] ψ ∘ a) :
    coefficient Y ((pullAction Y hol).smul g form) φ u v z =
      coefficient Y form ψ (fderiv ℂ a z u) (fderiv ℂ a z v) (a z) := by
  have hd : mfderiv J J ((fun y : Y.carrier => g⁻¹ • y) ∘ φ) z =
      mfderiv J J (ψ ∘ a) z := compat.mfderiv_eq
  rw [mfderiv_comp z (hol g⁻¹ _) hφ, mfderiv_comp z hψ ha.mdifferentiableAt] at hd
  rw [mfderiv_eq_fderiv] at hd
  have hu := congrArg (fun L : Y.model →L[ℂ] Y.model => L u) hd
  have hv := congrArg (fun L : Y.model →L[ℂ] Y.model => L v) hd
  change form.eval (g⁻¹ • φ z, _, _) = form.eval (ψ (a z), _, _)
  exact congrArg form.eval (Prod.ext compat.eq_of_nhds (Prod.ext hu hv))

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable (form : Tensor Y)
local notation "K" => @MulAction.stabilizer G (Tensor Y) _ (pullAction Y hol) form

/-- In a local lift of the symmetric-space map, smoothness of the action
in fiber coordinates gives joint smoothness of the descended tensor. -/
theorem descended_coefficient_smooth (H : E → G ⧸ K) (sectionBase : B → E)
    (g : B → G) (φ ψ : Y.model → Y.carrier) (a : B × Y.model → Y.model)
    (p : B × Y.model) (u v : Y.model)
    (lift : ∀ᶠ q : B × Y.model in 𝓝 p, H (sectionBase q.1) = QuotientGroup.mk (g q.1))
    (compat : ∀ᶠ q : B × Y.model in 𝓝 p,
      (fun y : Y.carrier => (g q.1)⁻¹ • y) ∘ φ =ᶠ[𝓝 q.2] ψ ∘ (fun z => a (q.1,z)))
    (coords : ∀ᶠ q : B × Y.model in 𝓝 p,
      MDifferentiableAt J J φ q.2 ∧ DifferentiableAt ℂ (fun z => a (q.1,z)) q.2 ∧
      MDifferentiableAt J J ψ (a q))
    (smooth : ContDiffAt ℝ ∞ a p)
    (ref : ContDiffAt ℝ ∞ (fun q : Y.model × (Y.model × Y.model) => coefficient Y form ψ q.2.1 q.2.2 q.1)
      (a p, fderiv ℝ a p (0,u), fderiv ℝ a p (0,v))) :
    ContDiffAt ℝ ∞ (fun q : B × Y.model =>
      coefficient Y (family Y hol form H (sectionBase q.1)) φ u v q.2) p := by
  apply (smooth_family_in_gauge smooth u v ref).congr_of_eventuallyEq
  have hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ a q :=
    ((smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      (fun _ h => h.differentiableAt (by norm_num))
  filter_upwards [lift, compat, coords, hd] with q hq hc hφ hdq
  have fam : family Y hol form H (sectionBase q.1) = (pullAction Y hol).smul (g q.1) form := by
    letI := pullAction Y hol
    change MulAction.ofQuotientStabilizer G form (H (sectionBase q.1)) = _
    rw [hq]
    rfl
  rw [fam, coefficient_change_chart Y hol _ _ _ _ _ _ _ hφ.1 hφ.2.1 hφ.2.2 hc,
    vertical_derivative hdq hφ.2.1 u, vertical_derivative hdq hφ.2.1 v]

end NonlinearHodge.PaperGeometry.SuspendedMetric
