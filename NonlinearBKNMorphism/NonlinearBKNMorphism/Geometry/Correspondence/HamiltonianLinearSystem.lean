import NonlinearBKNMorphism.Geometry.Correspondence.OrbitConnection
import NonlinearBKNMorphism.Geometry.Correspondence.DerivativeGluing

/-!
# Hamiltonian actions on the complete linear system

A moment for the curvature of the hyperplane metric gives a
holomorphic infinitesimal lift in each real direction. Exponentiating
these endomorphisms on the complete linear system suffices for
regularity of the projective orbits. No group linearization is required.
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
variable {I J : Type} [Fintype I] [Fintype J] {K : KahlerBase.{u}}
    {L : ReductiveOfKahlerType K} {c : Coordinates L.Y I}

attribute [local instance] projRealModel projRealTower

namespace ChernHamiltonian

variable {ρ : L.Y.carrier → ℝ} {h : L.Y.carrier → ℝ} {v : L.G.Lie}
    (m : ChernHamiltonian L c ρ v h)

private theorem log_change (U W : V I →L[ℂ] ℂ) (y : L.Y.carrier)
    (hu : U (c.lift y) ≠ 0) (hw : W (c.lift y) ≠ 0) :
    logNorm c ρ W y = logNorm c ρ U y + Real.log (‖W (c.lift y) / U (c.lift y)‖ ^ 2) := by
  unfold logNorm
  rw [norm_div,div_pow,Real.log_div (pow_ne_zero _ (norm_ne_zero_iff.mpr hw))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))]
  ring

include m in
theorem change (U W : V I →L[ℂ] ℂ) (y : L.Y.carrier)
    (hu : U (c.lift y) ≠ 0) (hw : W (c.lift y) ≠ 0) :
    coefficient L c ρ v h W y = coefficient L c ρ v h U y +
      orbitDeriv L v (fun x => W (c.lift x) / U (c.lift x)) y /
        (W (c.lift y) / U (c.lift y)) := by
  let f := fun x => W (c.lift x) / U (c.lift x)
  let e := chartAt L.Y.model y
  have hy : y ∈ e.source := mem_chart_source _ _
  have ht := e.map_source hy
  have hf : MDifferentiableAt 𝓘(ℂ,L.Y.model) 𝓘(ℂ,ℂ) f y :=
    c.section_diff (c.linear_mem W) y U hu
  have hg : DifferentiableAt ℂ (f ∘ e.symm) (e y) :=
    mdifferentiableAt_iff_differentiableAt.mp
      (hf.comp_of_eq _ ((mdifferentiable_chart (I := 𝓘(ℂ,L.Y.model)) y).symm.mdifferentiableAt ht)
        (e.left_inv hy))
  have hn : (f ∘ e.symm) (e y) ≠ 0 := by
    rw [Function.comp_apply,e.left_inv hy]
    exact div_ne_zero hw hu
  have he : ∀ᶠ z in 𝓝 (e y), weight c ρ W y z =
      weight c ρ U y z + Real.log (‖(f ∘ e.symm) z‖ ^ 2) := by
    have hh : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
      simpa only [e.left_inv hy] using (e.symm.continuousAt ht).tendsto
    filter_upwards [hh.eventually ((c.open_nonzero U).eventually_mem hu),
      hh.eventually ((c.open_nonzero W).eventually_mem hw)] with z hU hW
    exact log_change U W (e.symm z) hU hW
  have hd := (m.smooth y U _ ht (by rwa [e.left_inv hy])).differentiableAt (by decide)
  have ha := lineForm_change hd hg hn he (field L v y (e y))
  have eq : (f ∘ e.symm) (e y) = W (c.lift y) / U (c.lift y) := by
    rw [Function.comp_apply,e.left_inv hy]
  rw [eq] at ha
  rw [m.expression y y W hy hw,m.expression y y U hy hu,ha,orbitDeriv_chart L v f y y hy hf]
  ring

include m in
theorem sectionDerivative : c.SectionDerivative (flow L v) :=
  sectionDerivative_of_local L c v (coefficient L c ρ v h) m.holomorphic m.change

end ChernHamiltonian

/-- The moment is required separately in each real direction. Even
the hyperplane metric may depend on the direction. -/
def PolarizedHamiltonian (L : ReductiveOfKahlerType K) (c : Coordinates L.Y I)
    (H : Subgroup L.G.Points) : Prop :=
  ∀ v : L.G.Lie, L.G.Tangent (H : Set L.G.Points) v.val →
    ∃ ρ h, ChernHamiltonian L c ρ v h

namespace PolarizedHamiltonian

variable {H : Subgroup L.G.Points} (m : PolarizedHamiltonian L c H)
    (hk : L.G.CompactRealForm (H : Set L.G.Points))

include m hk in
theorem complete_linear (b : Module.Basis J ℂ c.sections) :
    LinearOrbits L (c.completeEmbedding b) := by
  apply L.G.of_real_generators L.connected.isPreconnected H hk
    (Realizes L (c.completeEmbedding b)) (fun _ _ => Realizes.mul)
  intro v hv t
  obtain ⟨ρ,h,hm⟩ := m v hv
  exact hm.sectionDerivative.matrices (flow_zero L v) (flow_add L v)
    (fun y => (flow_holomorphic L v y).continuous) b t

include m hk in
theorem regular [CompactSpace L.Y.carrier] : RegularOrbits (L := L) c := by
  let _ := c.finite_sections
  let b := Module.finBasis ℂ c.sections
  exact Polarized.regular_of_complete b (m.complete_linear hk b)

end PolarizedHamiltonian
end NonlinearBKNMorphism.ProjectiveMonodromy
