import NonlinearBKNMorphism.Geometry.Subfibrations.FiberSubmanifold

/-!
# Smooth inverse charts with complex-linear differential

On a finite-dimensional manifold, a smooth open partial homeomorphism to
the model with injective derivative has a smooth inverse. The inverse
preserves the complex structure whenever the forward derivative does.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Graphs.ComplexCoordinates
open scoped Manifold ContDiff Topology

section RealInverse

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace Y] [ChartedSpace V Y]

private theorem inverse_of_injective [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ Y]
    (c : OpenPartialHomeomorph Y V)
    (hc : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ c c.source)
    (hi : ∀ y ∈ c.source, Function.Injective (D V V c y)) :
    ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ c.symm c.target := by
  let _ := FiniteDimensional.completeSpace ℝ V
  intro z hz
  let y := c.symm z
  let a := chartAt V y
  let b := a y
  let g := a.symm.trans c
  have ha : y ∈ a.source := mem_chart_source _ _
  have ht : z ∈ g.target := ⟨hz,ha⟩
  have hb : b ∈ a.target := a.map_source ha
  have hy : a.symm b ∈ c.source := by
    rw [show a.symm b = y from a.left_inv ha]
    exact c.map_target hz
  have fwd : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ a a.source := contMDiffOn_chart
  have rev : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ a.symm a.target := contMDiffOn_chart_symm
  have hrev := rev.contMDiffAt (a.open_target.mem_nhds hb)
  have hfwd := fwd.contMDiffAt (a.open_source.mem_nhds (a.map_target hb))
  have hcy := hc.contMDiffAt (c.open_source.mem_nhds hy)
  have hg : ContDiffAt ℝ ∞ g b := contMDiffAt_iff_contDiffAt.mp (hcy.comp b hrev)
  have inj : Function.Injective (fderiv ℝ g b) := by
    have left := realD_left_inv a.symm hb (hrev.mdifferentiableAt (by simp))
      (hfwd.mdifferentiableAt (by simp))
    change Function.Injective (fderiv ℝ (c ∘ a.symm) b)
    rw [← realD_model, realD_comp b (hcy.mdifferentiableAt (by simp))
      (hrev.mdifferentiableAt (by simp))]
    exact (hi _ hy).comp left.injective
  let L := (LinearEquiv.ofBijective (fderiv ℝ g b).toLinearMap
    ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have hgi : ContDiffAt ℝ ∞ g.symm z :=
    g.contDiffAt_symm (f₀' := L) ht (hg.differentiableAt (by simp)).hasFDerivAt hg
  refine ContMDiffAt.contMDiffWithinAt ?_
  apply (hrev.comp z (contMDiffAt_iff_contDiffAt.mpr hgi)).congr_of_eventuallyEq
  filter_upwards [g.open_target.eventually_mem ht] with t ht
  exact (a.left_inv ht.2).symm

end RealInverse

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
  [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℂ,V) 1 Y]

/-- An injective complex-linear chart derivative gives a smooth inverse
with complex-linear derivative. -/
theorem smooth_chart_inverse (c : OpenPartialHomeomorph Y V)
    (hc : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ c c.source)
    (hi : ∀ y ∈ c.source, Function.Injective (D V V c y))
    (hl : ∀ y ∈ c.source, ∀ v, D V V c y (Complex.I • v) = Complex.I • D V V c y v) :
    ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ c.symm c.target ∧
      ∀ z ∈ c.target, ∀ v, D V V c.symm z (Complex.I • v) = Complex.I • D V V c.symm z v := by
  let _ := Graphs.realBaseSmooth V Y
  let _ : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V
  have hr := inverse_of_injective c hc hi
  let C : Chart (fun _ : Y => (Complex.I • LinearMap.id : V →ₗ[ℝ] V)) V :=
    { e := c
      forward := fun _ hy => (hc.contMDiffAt (c.open_source.mem_nhds hy)).of_le (by simp)
      inverse := fun _ hz => (hr.contMDiffAt (c.open_target.mem_nhds hz)).of_le (by simp)
      cr := hl }
  exact ⟨hr, fun _ hz v => C.cr_inv hz v⟩

end NonlinearBKNMorphism.Coupling.Global
