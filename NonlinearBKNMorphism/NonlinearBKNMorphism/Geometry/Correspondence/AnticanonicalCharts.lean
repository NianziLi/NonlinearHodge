import NonlinearBKNMorphism.Geometry.Correspondence.AnticanonicalPower

/-!
# Anticanonical sections in ordinary manifold charts

Multiplying the preferred coefficients of a section of (det TY)^n
by the nth power of the forward chart determinant gives its
holomorphic coordinates. We pass from those charts to arbitrary
holomorphic parameter germs with nonsingular differential.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open LinearSlice Filter Subfibrations Coupling.Global
open Graphs.Suspension.PathCover Graphs.Suspension.PathCover.RicciVolume
open HarmonicMetric.DetMetric RicciGenerator SuspendedMetric.Kahler
open scoped Manifold Topology ContDiff
open private smooth_parameter from
  NonlinearBKNMorphism.Geometry.Correspondence.RicciFrames
open private real_derivative from NonlinearBKNMorphism.Geometry.Correspondence.SuspendedKahler

universe u
attribute [local instance] realModel realTower realManifold

set_option maxHeartbeats 1200000
variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
    {I : Type} [Fintype I] (c : Coordinates L.Y I)

local notation "Y" => L.Y.carrier
local notation "E" => L.Y.model
local notation "J" => 𝓘(ℂ,E)
local notation "R" => 𝓘(ℝ,E)


def sectionCoordinates (n : ℕ) (y : Y) (z : E) : V I :=
  let d := chartAt E y
  let T : E →L[ℂ] E := mfderiv J J d (d.symm z)
  (LinearMap.det T.toLinearMap ^ n) • c.lift (d.symm z)

/-- Test holomorphicity in one preferred chart at each point. -/
def AnticanonicalSections (n : ℕ) : Prop :=
  ∀ y : Y, ∀ᶠ z in 𝓝 (chartAt E y y), DifferentiableAt ℂ (sectionCoordinates L c n y) z

private theorem det_deriv {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] {ψ : B → B} {x : B} (h : ContDiffAt ℂ ∞ ψ x) :
    ContDiffAt ℂ ∞ (fun z => LinearMap.det (fderiv ℂ ψ z).toLinearMap) x := by
  classical
  let b := Module.finBasis ℂ B
  have hT := h.fderiv_right (m := ∞) (by simp)
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply]
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  apply contDiffAt_prod
  intro r _
  let U := (b.coord (σ r)).toContinuousLinearMap
  exact U.contDiff.contDiffAt.comp x (hT.clm_apply contDiffAt_const)

theorem power_of_sections {n : ℕ} (hc : AnticanonicalSections L c n) :
    AnticanonicalPower L c n := by
  intro φ x hφ hi
  let y := φ x
  let d := chartAt E y
  let ψ := d ∘ φ
  have hy : φ x ∈ d.source := mem_chart_source _ _
  have hd := hφ.self_of_nhds.continuousAt.eventually (d.open_source.eventually_mem hy)
  have hψ : ∀ᶠ z in 𝓝 x, MDifferentiableAt J J ψ z := by
    filter_upwards [hφ,hd] with z hz hdz
    exact ((mdifferentiable_chart (I := J) y).mdifferentiableAt hdz).comp z hz
  obtain ⟨O,hO,ho,hx⟩ := mem_nhds_iff.mp hψ
  have h₁ : ContDiffAt ℂ ∞ ψ x :=
    contMDiffAt_iff_contDiffAt.mp ((holomorphic_smoothOn ho (g := ψ)
      (fun _ hz => (hO hz).mdifferentiableWithinAt)).contMDiffAt (ho.mem_nhds hx))
  have hi' : Function.Injective (fderiv ℂ ψ x) := by
    have h₀ : Function.Injective (D E E ψ x) := by
      have he := mfderiv_comp x ((mdifferentiable_chart (I := R) y).mdifferentiableAt hy)
        (smooth_parameter L hφ).self_of_nhds
      have h (a : E) : D E E ψ x a = D E E φ x a :=
        (DFunLike.congr_fun he a).trans (Bochner.Line.Atlas.chart_center (B := E) y _)
      intro a b e
      exact hi ((h a).symm.trans (e.trans (h b)))
    have he (a : E) : D E E ψ x a = fderiv ℂ ψ x a := by
      unfold D
      rw [mfderiv_eq_fderiv,((h₁.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv]
      rfl
    intro a b h
    exact h₀ ((he a).trans (h.trans (he b).symm))
  let j := fun z => LinearMap.det (fderiv ℂ ψ z).toLinearMap
  have hj : j x ≠ 0 := det_ne_zero hi'
  have hs : ContDiffAt ℂ ∞ (sectionCoordinates L c n y) (ψ x) := by
    obtain ⟨U,hU,hUo,hUy⟩ := mem_nhds_iff.mp (hc y)
    have he : DifferentiableOn ℂ (sectionCoordinates L c n y) U :=
      fun _ hz => (hU hz).differentiableWithinAt
    exact (MultiComplexRegularity.differentiableOn_contDiffOn_complex hUo he).contDiffAt
      (hUo.mem_nhds hUy)
  let t := fun z => (j z ^ n)⁻¹ • sectionCoordinates L c n y (ψ z)
  have hj' : ContDiffAt ℂ ∞ j x := det_deriv h₁
  refine ⟨t,((hj'.pow n).inv (pow_ne_zero n hj)).smul (hs.comp x h₁),?_⟩
  filter_upwards [hφ,hd,hj'.continuousAt.eventually_ne hj] with z hz hdz hne
  let T : E →L[ℂ] E := mfderiv J J d (φ z)
  let A := coordinateJac L φ z
  have he : fderiv ℂ ψ z = T.comp A := by
    have h := mfderiv_comp z ((mdifferentiable_chart (I := J) y).mdifferentiableAt hdz) hz
    rw [mfderiv_eq_fderiv] at h
    exact h
  have he' : j z = LinearMap.det T.toLinearMap * LinearMap.det A.toLinearMap := by
    unfold j
    rw [he]
    exact LinearMap.det_comp _ _
  have ht : sectionCoordinates L c n y (ψ z) =
      LinearMap.det T.toLinearMap ^ n • c.lift (φ z) := by
    unfold sectionCoordinates
    simp only [ψ,Function.comp_apply]
    rw [show (chartAt E y).symm (chartAt E y (φ z)) = φ z from d.left_inv hdz]
  change _ = LinearMap.det A.toLinearMap ^ n • ((j z ^ n)⁻¹ • sectionCoordinates L c n y (ψ z))
  rw [ht,smul_comm _ ((j z ^ n)⁻¹),
    smul_smul (LinearMap.det A.toLinearMap ^ n),← mul_pow,mul_comm,← he',
    inv_smul_smul₀ (pow_ne_zero n hne)]

end NonlinearBKNMorphism.ProjectiveMonodromy
