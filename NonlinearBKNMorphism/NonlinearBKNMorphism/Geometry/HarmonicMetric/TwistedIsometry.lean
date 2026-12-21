import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedRigid
import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedField
import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedProduct
import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedRotationPull
import NonlinearBKNMorphism.Geometry.HarmonicMetric.KahlerConstant
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RotationPotential

/-!
# Every polarized cscK form on the nontrivial ruling admits the sign isometry

Along the circle orbit of the form the potential is fixed on both
distinguished sections. The cscK variation theorem makes the velocity
a real holomorphy potential. The two section values force that velocity
to vanish. We use no classification of the polarized automorphism group.
-/

noncomputable section
open Set Filter Topology Complex
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000

theorem fixed_axes (u : ℂ) (s : ℝ) (y : Twisted u) (hy : y ∈ axes u) :
    (rotation u s).e y = y := by
  obtain ⟨i,z,rfl⟩ := hy
  rw [rotate_param]
  simp [spin]

theorem initial (u : ℂ) (om : Forms 2 (Twisted u)) : pull (rotation u 0) om = om := by
  funext c
  have h : move (rotation u 0) c = c := by
    cases c
    simp only [move]
    congr 1
    exact funext fun x => rotate_zero u _
  exact congrArg om h

theorem sign_isometry (u : ℂ) (hu : ‖u‖ = 1) (hn : u ≠ 1)
    {om : Forms 2 (Twisted u)} (ho : Kahler om) (hL : InChernClass (polarization u) om)
    (hc : ∃ r : ℝ, ∀ c : Patch 2 (Twisted u), ∀ x ∈ c.dom, scalar (om c) x = r) :
    pull (rotation u 1) om = om := by
  obtain ⟨Ω,hΩ,_,hl,_⟩ := polarized_product u
  obtain ⟨φ,hφ,he⟩ := potential_difference u hΩ hl ho hL
  obtain ⟨r,hr⟩ := hc
  let η := fun t => pull (rotation u t) om
  let p := fun t => φ ∘ (rotation u t).e
  have hη (s : ℝ) : Kahler (η s) := pull_kahler _ ho
  have h₀ : η 0 = om := initial u om
  refine Eq.trans (b := η 0) ?_ h₀
  apply variation_trivial_of_rigid η Ω p hη
    (path_pull_smooth (rotation u) (rotate_smooth u) ho)
    (path_potential_smooth (rotation u) (rotate_smooth u) hφ)
    (fun s => pull_potential (rotation u s) (rotate_product u s hΩ hl) he)
    (fun s _ => ⟨r,pull_scalar (rotation u s) hr⟩)
  refine ⟨axes u,fun y hy s => ?_,?_⟩
  · simp only [p,Function.comp_apply,fixed_axes u s y hy,rotate_zero]
  · intro s _ f hf hz W hw hh hg
    exact rigid hu hn (hη s) f hf hz W (field_law u hu W hw hh) hg

end NonlinearBKNMorphism.Polarized.Jumping.Twisted

