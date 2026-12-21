import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianBundle
import NonlinearBKNMorphism.Geometry.Subfibrations.VerticalPullback

/-! # The pullback fiberwise Kähler metric, including singular base changes -/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)


namespace Cartesian

universe a

variable {D : Type u} {M : Type a} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ D] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (p : M → S) (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)

local notation "E" => D × V
attribute [local instance] baseChangeRank baseChangeReal


local instance originalReal : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

set_option maxHeartbeats 900000 in
def metric (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p) (g : FiberwiseKahlerMetric P) :
    letI := atlas P p hp
    letI := manifold P p hp
    FiberwiseKahlerMetric (bundle P p hp) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  let e := fiberEquiv P p hp
  have h := VerticalForms.regular_pull (bundle P p hp) P g (forget p P.f)
    (fun t => (e t).toLinearMap) (smooth P p hp).right (fun _ _ => rfl)
  have inv (t : Cartesian p P.f) (v w : verticalSpace D V («over» p P.f) t) :
      g.omegaRel.form t.val.2 (fiberEquiv P p hp t (verticalJ P p hp t v))
        (fiberEquiv P p hp t (verticalJ P p hp t w)) = g.omegaRel.form t.val.2 (e t v) (e t w) := by
    rw [fiberEquiv_complex,fiberEquiv_complex]
    exact g.omegaRel.invariant _ _ _
  have pos (t : Cartesian p P.f) (v : verticalSpace D V («over» p P.f) t) (hv : v ≠ 0) :
      0 < g.omegaRel.form t.val.2 (e t v) (fiberEquiv P p hp t (verticalJ P p hp t v)) := by
    rw [fiberEquiv_complex]
    exact (g.kahler (P.f t.val.2) ⟨t.val.2,rfl⟩).1 _ ((e t).map_ne_zero_iff.mpr hv)
  exact VerticalForms.metric _ _ h (fun t v =>
    g.omegaRel.alternating t.val.2 (e t v)) inv pos

theorem metric_apply (g : FiberwiseKahlerMetric P) (t : Cartesian p P.f) :
    letI := atlas P p hp
    letI := manifold P p hp
    ∀ v w, (metric P p hp g).omegaRel.form t v w =
      g.omegaRel.form t.val.2 (fiberEquiv P p hp t v) (fiberEquiv P p hp t w) := by
  intro v w
  rfl

end Cartesian
end NonlinearBKNMorphism.Subfibrations
