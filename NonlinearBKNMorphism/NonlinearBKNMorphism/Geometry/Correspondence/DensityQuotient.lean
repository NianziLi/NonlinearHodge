import NonlinearBKNMorphism.Geometry.Correspondence.DensityDescent
import NonlinearBKNMorphism.Geometry.Correspondence.PositiveDensity
import NonlinearBKNMorphism.Geometry.HarmonicMetric.DensityChern

/-! # The prescribed anticanonical curvature on the monodromy bundle -/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Hamiltonian Coupling Sections Bochner MeasureTheory SmoothMorphism
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.RelativelyKahlerFibrations.Definition42

open HarmonicMetric

universe u v
attribute [local instance] comparisonReal comparisonTower comparisonManifold comparisonConnected
  comparisonMeasurable comparisonBorel comparisonSpace comparisonBorelSpace
  quotientMeasurable quotientBorel chartsModule chartsTower
set_option maxHeartbeats 3400000
open ProjectiveMonodromy
open Coupling.Global GeometricData



set_option synthInstance.maxHeartbeats 350000
set_option maxSynthPendingDepth 6

namespace MatrixMetric

open VerticalDet ComplexCoordinates
attribute [local instance] structureAction tensorAction
attribute [local instance] groupTopology groupCharts topologicalGroup compactSpace
  lieGroup measurable borelSpace continuousAction smoothAction cosetAction

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K}
    [Nonempty L.Y.carrier]
    (m : MatrixMetric L)
    (h : HilbertModel L.Y.model)

local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)

open Filter Subfibrations MetricChart
open private transfer_slice from NonlinearBKNMorphism.Geometry.Correspondence.FanoModel

theorem density_on_quotient (r : m.SmoothReduction) (hr : r.Harmonic)
    (w : L.Y.carrier → ℝ) (hi : ∀ k : m.group, ∀ y, w (L.act k.val y) = w y)
    (l : ℝ) (ke : let _ := h.aligned
      RicciVolume.PositiveDensity L m.form w (LinearEquiv.refl ℂ _) l)
    (C : BaseCover (dolbeaultJ (monodromyBundle L) (r.splitting hr).dolbeault))
    (hC : C.toCover.Smooth) :
    let _ := h.aligned
    VerticalDet.PositiveDensity C hC (r.splitting hr).g (r.descend w) l := by
  let _ := h.aligned
  rintro _ i ⟨t,z⟩ htarget a b
  let c := C.product hC i
  let g := (r.splitting hr).g
  have ht : (t,z) ∈ c.c.target := htarget
  let j := r.charts.atPoint (slice c t z)
  let φ := j.fiber ∘ slice c t
  have he : ∀ᶠ u in 𝓝 z, MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,V) φ u ∧
      (∀ a b, pairing c g (t,u) a b = m.form.eval (φ u,D V V φ u a,D V V φ u b)) ∧
      r.descend w (slice c t u) = w (φ u) := by
    have hs := (continuous_const (y := t)).prodMk (continuous_id (X := V))
    filter_upwards [hs.continuousAt.eventually (c.c.open_target.eventually_mem ht),
      (slice_smooth c ht).continuousAt.eventually
        (j.c.open_source.eventually_mem (r.charts.mem (slice c t z)))] with u hu hj
    have e := transfer_slice (M := fun y v w => m.form.eval (y,v,w))
      (fun y a b => m.kahler.smul Complex.I y a b) c hu
      (j.fiber_diff hj) (r.data.fiber_complex j _ hj) (g := g) (fun v w => by
        have eq := (r.closed_inducing.2.2.1.restricts (slice c t u) v w).symm
        exact eq.trans ((r.charts.vertical j hj v.val w.val v.property w.property).trans
          (r.data.model _ _ _)))
    exact ⟨e.1,e.2,r.descend_fiber w hi j hj⟩
  have eq := he.self_of_nhds.2.1
  have hz (y : L.Y.carrier) (v : V) : m.form.eval (y,0,v) = 0 := by
    rw [m.kahler.hermitian]
    simpa using congrArg star (m.kahler.smul 0 y v v)
  have hin : Function.Injective (D V V φ z) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hne
    have hp : 0 < (pairing c g (t,z) v v).re := (hermitian c g ht).pos v hne
    rw [eq,hv,hz] at hp
    exact (lt_irrefl 0 hp)
  have heq : (fun u => adjustedLog C hC i g (r.descend w) (t,u)) =ᶠ[𝓝 z] fun u =>
      Real.log (DetMetric.weight (fun a b => m.form.eval (φ u,D V V φ u a,D V V φ u b))) +
        w (φ u) := by
    filter_upwards [he] with u hu
    exact congrArg₂ (· + ·) (congrArg (Real.log ∘ DetMetric.weight)
      (funext fun a => funext (hu.2.1 a))) hu.2.2
  exact (congrArg (fun F : V [⋀^Fin 2]→L[ℝ] ℝ => -(4 * Real.pi)⁻¹ * F ![a,b])
    (levi_congr heq)).trans ((ke φ z (he.mono fun _ hu => hu.1) hin a b).trans
      (congrArg (fun r : ℂ => l * r.im) (eq a b).symm))

end MatrixMetric
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
