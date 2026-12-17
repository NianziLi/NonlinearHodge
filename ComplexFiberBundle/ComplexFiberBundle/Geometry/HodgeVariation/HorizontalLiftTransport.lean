import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamComplete
import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleDeRhamDifferential
import ComplexFiberBundle.Geometry.ParallelTransport.SmoothCompleteProducts

namespace NzLean.GaussManin

open NonlinearHodge
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open NonlinearHodge.PaperGeometry.FlatCharts
open scoped Manifold ContDiff

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

attribute [local instance] Submersion.underlyingRealManifold

universe u v w

variable {S X Y : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {ι : Type w} {κ : Type u} {a : VariationAtlas.{u,v,w} D ι}
  {π : X.carrier → S.carrier}
  {τ : ∀ z, TangentSequence.HorizontalLift (E := X.model) (B := S.model) π z}
  {A : HorizontalProducts X S Y π τ κ}

/-- Auxiliary step for Nonlinear harmonic bundles, Theorem 6.32
(Introduction, Theorem 1.16). In the geometric setting of
`DeRhamComparison.gm_complete`, the forward comparison carries the given
Gauss–Manin lift to a τ-horizontal lift on the same closed interval.
The within-set derivatives retain the equations at both endpoints.
The full theorem still requires the moduli spaces and the nonabelian Hodge
comparison for an arbitrary curve family. -/
theorem forwardHorizontalLiftOnIcc (G : DeRhamComparison a A) (h : a.SmoothPatches)
    (γ : ℝ → S.carrier) (c : ℝ → D.total.carrier) (l r : ℝ)
    (hc : ∀ t ∈ Set.Icc l r, D.projection (c t) = γ t ∧
      HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D.total.model) c (Set.Icc l r) t
        (a.gmVelocity γ t (c t))) :
    ∀ t ∈ Set.Icc l r, π ((G.comparison ∘ c) t) = γ t ∧
      HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,X.model) (G.comparison ∘ c) (Set.Icc l r) t
        (PlaqueAtlas.horizontalVelocity (X := X) (B := S) (f := π) τ γ t
          ((G.comparison ∘ c) t)) := by
  intro t ht
  obtain ⟨proj, deriv⟩ := hc t ht
  constructor
  · exact (G.over (c t)).trans proj
  · have d : HasMFDerivAt 𝓘(ℝ,D.total.model) 𝓘(ℝ,X.model)
        G.comparison (c t) (G.differential h (c t)) :=
      ((G.smoothComparison h).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    -- Compose within the original interval, then identify the velocity on each vector.
    apply (d.comp_hasMFDerivWithinAt t deriv).congr_mfderiv
    exact ContinuousLinearMap.ext fun v =>
      G.differential_gm h (c t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,S.model) γ t v)

end NzLean.GaussManin
