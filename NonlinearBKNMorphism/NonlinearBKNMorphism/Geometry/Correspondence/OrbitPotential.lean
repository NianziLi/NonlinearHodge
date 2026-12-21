import NonlinearBKNMorphism.Geometry.Correspondence.PotentialDisks
import NonlinearBKNMorphism.Geometry.Correspondence.OrbitMixedDerivative
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexJacobian

/-!
# A common local potential for a family of pullbacks

The spatial and time coefficients are pullbacks of the same covector.
In a preferred chart both are partial antiholomorphic differentials of
the scalar potential composed with the family. Commutation of their
antiholomorphic derivatives then follows from the real Hessian identity.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open NonlinearHodge.PaperGeometry SuspendedMetric.Kahler
open Coupling.Global Vanishing.Scalar Filter Set
open scoped Manifold ContDiff Topology

universe u
attribute [local instance] covectorReal covectorTower covectorManifold

variable {Y : ComplexManifold.{u}}

section Pullback

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] {x : B}

/-- Antilinear projection commutes with pullback by a holomorphic
parameterization, written in a chart around its value. -/
theorem potential_pullback {α : Y.carrier → Y.model →L[ℝ] ℂ}
    {G : B → Y.carrier} {p : Y.carrier} {φ : Y.model → ℂ}
    (hG : MDifferentiableAt 𝓘(ℂ, B) 𝓘(ℂ, Y.model) G x)
    (hp : G x ∈ (chartAt Y.model p).source)
    (hφ : DifferentiableAt ℝ φ (chartAt Y.model p (G x)))
    (hα : barPart (fderiv ℝ φ (chartAt Y.model p (G x))) =
      inParameter α (chartAt Y.model p).symm (chartAt Y.model p (G x))) :
    (α (G x)).comp (D B Y.model G x) =
      barPart (fderiv ℝ (φ ∘ (chartAt Y.model p ∘ G)) x) := by
  let c := chartAt Y.model p
  let g := c ∘ G
  have hg : DifferentiableAt ℂ g x := mdifferentiableAt_iff_differentiableAt.mp
    (((mdifferentiable_chart (I := 𝓘(ℂ, Y.model)) p).mdifferentiableAt hp).comp x hG)
  have hr := hg.restrictScalars ℝ
  have hi := (mdifferentiable_chart (I := 𝓘(ℝ, Y.model)) p).symm.mdifferentiableAt
    (c.map_source hp)
  have he : c.symm ∘ g =ᶠ[𝓝 x] G := by
    filter_upwards [hG.continuousAt.eventually (c.open_source.eventually_mem hp)] with y hy
    exact c.left_inv hy
  have hd : D B Y.model G x = (D Y.model Y.model c.symm (g x)).comp (fderiv ℝ g x) := by
    have h := he.mfderiv_eq (I := 𝓘(ℝ, B)) (I' := 𝓘(ℝ, Y.model))
    rw [mfderiv_comp x hi hr.mdifferentiableAt, mfderiv_eq_fderiv] at h
    exact h.symm
  have hb : (α (G x)).comp (D B Y.model G x) =
      (barPart (fderiv ℝ φ (g x))).comp (fderiv ℝ g x) := by
    change barPart (fderiv ℝ φ (g x)) = inParameter α c.symm (g x) at hα
    have hcx : c.symm (g x) = G x := he.eq_of_nhds
    rw [hα, inParameter, hcx, hd, ContinuousLinearMap.comp_assoc]
  have hj (v : B) : fderiv ℝ g x (Complex.I • v) = Complex.I • fderiv ℝ g x v := by
    rw [hg.fderiv_restrictScalars ℝ]
    exact map_smul (fderiv ℂ g x) Complex.I v
  rw [hb, fderiv_comp x hφ hr]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, barPart_apply, hj]

end Pullback

variable (α : Y.carrier → Y.model →L[ℝ] ℂ) (F : ℂ × Y.model → Y.carrier)

/-- Pullback of the covector in the spatial variable. -/
def orbitPullSpace (z : ℂ × Y.model) : Y.model →L[ℝ] ℂ :=
  (α (F z)).comp (D Y.model Y.model (fun y => F (z.1, y)) z.2)

/-- Pullback in complex time, evaluated at the real unit vector. -/
def orbitPullTime (z : ℂ × Y.model) : ℂ :=
  α (F z) (D ℂ Y.model (fun s => F (s, z.2)) z.1 1)

variable {α F} {t : ℂ} {x : Y.model}
    (hα : HasPotentials (Y := Y) α)
    (hF : ∀ᶠ z in 𝓝 (t, x), MDifferentiableAt 𝓘(ℂ, ℂ × Y.model) 𝓘(ℂ, Y.model) F z)

include hα hF

/-- A single scalar potential gives both coefficients in an open
neighborhood of the chosen parameter and point. -/
theorem orbit_potential :
    ∃ f : ℂ × Y.model → ℂ, ContDiffAt ℝ ∞ f (t, x) ∧
      orbitPullSpace (Y := Y) α F =ᶠ[𝓝 (t, x)] orbitBarSpace f ∧
      orbitPullTime (Y := Y) α F =ᶠ[𝓝 (t, x)] orbitBarTime f := by
  let p := F (t, x)
  let c := chartAt Y.model p
  let g := c ∘ F
  have hp : F (t, x) ∈ c.source := mem_chart_source _ _
  obtain ⟨φ, hφ⟩ := hα p _ (c.map_source hp)
  have hU := hF.self_of_nhds.continuousAt.eventually (c.open_source.eventually_mem hp)
  have hg : ∀ᶠ z in 𝓝 (t, x), DifferentiableAt ℂ g z := by
    filter_upwards [hF, hU] with z hz hu
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((mdifferentiable_chart (I := 𝓘(ℂ, Y.model)) p).mdifferentiableAt hu).comp z hz)
  have hs : ContDiffAt ℝ ∞ g (t, x) := by
    let _ := FiniteDimensional.completeSpace ℂ Y.model
    obtain ⟨U, hu, ho, hm⟩ := mem_nhds_iff.mp hg
    have hd : DifferentiableOn ℂ g U := fun z hz => (hu hz).differentiableWithinAt
    exact ((MultiComplexRegularity.differentiableOn_contDiffOn_complex ho hd).contDiffAt
      (ho.mem_nhds hm)).restrict_scalars ℝ
  have hv := hs.continuousAt.eventually hφ
  refine ⟨φ ∘ g, hφ.self_of_nhds.1.comp (t, x) hs, ?_, ?_⟩
  · filter_upwards [hF, hU, hv] with z hz hu hw
    have hy : MDifferentiableAt 𝓘(ℂ, Y.model) 𝓘(ℂ, Y.model)
        (fun y => F (z.1, y)) z.2 := by
      exact hz.comp z.2 ((hasFDerivAt_prodMk_right (𝕜 := ℂ) z.1 z.2).differentiableAt.mdifferentiableAt)
    exact potential_pullback (Y := Y) (p := p) (φ := φ) hy hu
      (hw.1.differentiableAt (by simp)) hw.2
  · filter_upwards [hF, hU, hv] with z hz hu hw
    have ht : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Y.model) (fun s => F (s, z.2)) z.1 := by
      exact hz.comp z.1 ((hasFDerivAt_prodMk_left (𝕜 := ℂ) z.1 z.2).differentiableAt.mdifferentiableAt)
    exact DFunLike.congr_fun (potential_pullback (Y := Y) (p := p) (φ := φ) ht hu
      (hw.1.differentiableAt (by simp)) hw.2) 1

theorem orbitPullSpace_smooth : ContDiffAt ℝ ∞ (orbitPullSpace (Y := Y) α F) (t, x) := by
  obtain ⟨f, hf, h, _⟩ := orbit_potential hα hF
  exact (orbitBarSpace_smooth hf).congr_of_eventuallyEq h

theorem orbitPullTime_smooth : ContDiffAt ℝ ∞ (orbitPullTime (Y := Y) α F) (t, x) := by
  obtain ⟨f, hf, _, h⟩ := orbit_potential hα hF
  exact (orbitBarTime_smooth hf).congr_of_eventuallyEq h

theorem orbit_pull_mixed :
    (2 : ℝ)⁻¹ • (fderiv ℝ (fun s => orbitPullSpace (Y := Y) α F (s, x)) t 1 +
      Complex.I • fderiv ℝ (fun s => orbitPullSpace (Y := Y) α F (s, x)) t Complex.I) =
      barPart (fderiv ℝ (fun y => orbitPullTime (Y := Y) α F (t, y)) x) := by
  obtain ⟨f, hf, h₁, h₂⟩ := orbit_potential hα hF
  exact orbit_mixed_derivative_of_eventuallyEq (hf.of_le (by simp)) h₁ h₂

end NonlinearBKNMorphism.ProjectiveMonodromy
