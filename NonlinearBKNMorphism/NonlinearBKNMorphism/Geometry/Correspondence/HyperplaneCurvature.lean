import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianLinearSystem
import NonlinearBKNMorphism.Geometry.Correspondence.MomentChart

/-!
# Curvature of a hyperplane metric

The order of the arguments is chosen so that contraction in the first slot
is the differential of the Hamiltonian for the lifted action.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open LinearSlice Filter Set
open scoped Manifold Topology ContDiff

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u
variable {I : Type} [Fintype I] {K : KahlerBase.{u}}
    {L : ReductiveOfKahlerType K} {c : Coordinates L.Y I}

attribute [local instance] projRealModel projRealTower

open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Global
attribute [local instance] underlying

structure HyperplaneCurvature (L : ReductiveOfKahlerType K) (c : Coordinates L.Y I)
    (ρ : L.Y.carrier → ℝ) (Ω : Subfibrations.TwoForm L.Y.model L.Y.carrier) : Prop where
  smooth : Subfibrations.SmoothTwo Ω
  closed : Subfibrations.ClosedTwo Ω
  regular : ∀ p (U : V I →L[ℂ] ℂ) x, x ∈ (chartAt L.Y.model p).target →
    U (c.lift ((chartAt L.Y.model p).symm x)) ≠ 0 →
    ContDiffAt ℝ ∞ (weight c ρ U p) x
  curvature : ∀ p (U : V I →L[ℂ] ℂ) x, x ∈ (chartAt L.Y.model p).target →
    U (c.lift ((chartAt L.Y.model p).symm x)) ≠ 0 →
    let A := lineForm (weight c ρ U p)
    ∀ u w : L.Y.model, (fderiv ℝ A x w) u - (fderiv ℝ A x u) w =
      Complex.I * (plot Ω (chartAt L.Y.model p).symm x ![u,w] : ℂ)

local notation "E" => L.Y.model
local notation "Y" => L.Y.carrier

theorem HyperplaneCurvature.hamiltonian {ρ : L.Y.carrier → ℝ}
    {Ω : Subfibrations.TwoForm L.Y.model L.Y.carrier} (m : HyperplaneCurvature L c ρ Ω)
    {v : L.G.Lie} {h : L.Y.carrier → ℝ}
    (hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ h)
    (hd : ∀ p (w : E), D E ℝ h p w = val Ω p ![field L v p (chartAt E p p),w]) :
    ChernHamiltonian L c ρ v h := by
  refine ⟨fun p U x hx hu => (m.regular p U x hx hu).of_le (by simp),?_,?_⟩
  · intro p x hx
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((hs.mdifferentiable (by simp) _).comp x
        ((mdifferentiable_chart (I := 𝓘(ℝ,E)) p).symm.mdifferentiableAt hx))
  intro p U x hx hu
  dsimp only
  intro w
  rw [m.curvature p U x hx hu,plot_eval,back_field L p v hx]
  have hb := (mdifferentiable_chart (I := 𝓘(ℝ,E)) p).symm.mdifferentiableAt hx
  have he := mfderiv_comp x (hs.mdifferentiable (by simp) _) hb
  rw [mfderiv_eq_fderiv] at he
  apply congrArg (fun t : ℝ => Complex.I * (t : ℂ))
  exact ((DFunLike.congr_fun he w).trans (hd _ _)).symm

end NonlinearBKNMorphism.ProjectiveMonodromy
