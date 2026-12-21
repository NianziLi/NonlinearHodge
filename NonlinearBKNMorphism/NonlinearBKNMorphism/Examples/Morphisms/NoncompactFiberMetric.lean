import NonlinearBKNMorphism.Examples.Morphisms.NoncompactBundles
import NonlinearBKNMorphism.Examples.Morphisms.NoncompactTarget
import NonlinearBKNMorphism.Geometry.Subfibrations.RestrictedMetric

/-!
# The two fiberwise Kähler metrics of Example 6.13

Restrict the smooth closed forms on the quotient and on the product.
The induced real connections preserve the resulting relative forms.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact
open NonlinearBKNMorphism.Subfibrations.RestrictedMetric

open Graphs Graphs.Hamiltonian Coupling Coupling.Global Elliptic Translation DegreeChange
open scoped Topology Manifold ContDiff NonlinearBKNMorphism.Subexamples.Conic.Elliptic
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42

variable (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1)
local notation "P" => sourceBundle q h₀ h₁

def sourceFiberMetric : FiberwiseKahlerMetric P :=
  fiberMetric P (omega q h₀ h₁)
    (smooth_closed q h₀ h₁).1 (smooth_closed q h₀ h₁).2
    (by
      intro x a b
      erw [← (sourceJ q h₀ h₁).vertical x a,← (sourceJ q h₀ h₁).vertical x b]
      exact omega_type q h₀ h₁ x a.val b.val)
    (by
      intro x a ha
      erw [← (sourceJ q h₀ h₁).vertical x a]
      exact vertical_positive q h₀ h₁ x a.val a.property (fun h => ha (Subtype.ext h)))

def targetFiberMetric : FiberwiseKahlerMetric targetBundle :=
  fiberMetric targetBundle targetForm target_smooth_closed.1 target_smooth_closed.2
    (fun x a b => target_type x a.val b.val)
    (fun x a ha => target_vertical_positive x a.val a.property (fun h => ha (Subtype.ext h)))

theorem source_induces :
    Bochner.Induces (sourceFiberMetric q h₀ h₁) (metricConnection q h₀ h₁)
      (fun x => bilinear (val (omega q h₀ h₁) x)) where
  alternating _ := bilinear_isAlt (E := ℂ × ℂ) _
  restricts _ _ _ := rfl
  orthogonal x a b := by
    let v : ℂ × ℂ := b.val
    let u : ℂ × ℂ := (metricConnection q h₀ h₁).lift x a
    have h : v.1 = 0 := (projection_derivative q h₀ h₁ ℝ x v).symm.trans b.property
    change omega q h₀ h₁ x ![u,v] = 0
    rw [show v = (0,v.2) from Prod.ext h rfl]
    exact (kernel_iff q h₀ h₁ x u).mpr rfl v.2

theorem target_induces :
    Bochner.Induces targetFiberMetric productConnection (fun x => bilinear (val targetForm x)) where
  alternating _ := bilinear_isAlt (E := ℂ × ℂ) _
  restricts _ _ _ := rfl
  orthogonal x a b := (target_full_kernel_iff x (a,0)).mpr rfl b.val

theorem source_preserves :
    PreservesFiberForm (sourceFiberMetric q h₀ h₁) (metricConnection q h₀ h₁) :=
  preserves_of_closed P (omega q h₀ h₁) (smooth_closed q h₀ h₁).1
    (smooth_closed q h₀ h₁).2 (source_induces q h₀ h₁)

theorem target_preserves : PreservesFiberForm targetFiberMetric productConnection :=
  preserves_of_closed targetBundle targetForm target_smooth_closed.1
    target_smooth_closed.2 target_induces

end NonlinearBKNMorphism.GraphDegree.Noncompact
