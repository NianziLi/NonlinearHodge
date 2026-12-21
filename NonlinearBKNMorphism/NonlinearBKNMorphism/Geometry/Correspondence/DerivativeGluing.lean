import NonlinearBKNMorphism.Geometry.Correspondence.InfinitesimalSections
import NonlinearBKNMorphism.Geometry.Correspondence.OrbitGenerator

/-!
# Gluing the infinitesimal action on hyperplane sections

Differentiation along the holomorphic flow preserves holomorphic germs.
The logarithmic derivative of the change of a hyperplane frame is the
correction term in the transformation law for the local coefficient.
This gives a global holomorphic section for each input section without
requiring any regularity of the chosen homogeneous representatives.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open Filter Set
open scoped Manifold Topology

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u
variable {I : Type} [Fintype I] {K : KahlerBase.{u}}
    (L : ReductiveOfKahlerType K) (c : Coordinates L.Y I) (v : L.G.Lie)

local notation "JY" => 𝓘(ℂ,L.Y.model)
local notation "JC" => 𝓘(ℂ,ℂ)

/-- Derivative at time zero along the specified one-parameter group. -/
def orbitDeriv (f : L.Y.carrier → ℂ) (y : L.Y.carrier) : ℂ :=
  deriv (fun t : ℂ => f (flow L v t y)) 0

theorem orbitDeriv_hasDerivAt (f : L.Y.carrier → ℂ) (y : L.Y.carrier)
    (hf : MDifferentiableAt JY JC f y) :
    HasDerivAt (fun t : ℂ => f (flow L v t y)) (orbitDeriv L v f y) 0 := by
  have h := hf.comp_of_eq 0 (flow_holomorphic L v y 0) (flow_zero L v y)
  exact (mdifferentiableAt_iff_differentiableAt.mp h).hasDerivAt

set_option maxHeartbeats 600000 in
/-- The orbit derivative is the differential in a chart applied to the
holomorphic infinitesimal generator in that chart. -/
theorem orbitDeriv_chart (f : L.Y.carrier → ℂ) (p y : L.Y.carrier)
    (hy : y ∈ (chartAt L.Y.model p).source) (hf : MDifferentiableAt JY JC f y) :
    orbitDeriv L v f y =
      fderiv ℂ (f ∘ (chartAt L.Y.model p).symm) (chartAt L.Y.model p y)
        (field L v p (chartAt L.Y.model p y)) := by
  let e := chartAt L.Y.model p
  have hy₀ : flow L v 0 y ∈ e.source := by rwa [flow_zero]
  have hf' : DifferentiableAt ℂ (f ∘ e.symm) (e (flow L v 0 y)) := by
    rw [flow_zero]
    exact mdifferentiableAt_iff_differentiableAt.mp
      (hf.comp_of_eq (e y) ((mdifferentiable_chart (I := JY) p).mdifferentiableAt_symm
        (e.map_source hy)) (e.left_inv hy))
  have hd := hf'.hasFDerivAt.comp_hasDerivAt 0 (flow_chart_deriv L v p y 0 hy₀)
  have he : (fun t => f (flow L v t y)) =ᶠ[𝓝 (0 : ℂ)]
      (f ∘ e.symm) ∘ (fun t => e (flow L v t y)) := by
    filter_upwards [(flow_holomorphic L v y 0).continuousAt.eventually
      (e.open_source.eventually_mem hy₀)] with t ht
    exact congrArg f (e.left_inv ht).symm
  have h := (hd.congr_of_eventuallyEq he).deriv
  rw [flow_zero] at h
  exact h

/-- The derivative in complex time is holomorphic in the initial point. -/
theorem orbitDeriv_holomorphic (f : L.Y.carrier → ℂ) (y : L.Y.carrier)
    (hf : ∀ᶠ z in 𝓝 y, MDifferentiableAt JY JC f z) :
    MDifferentiableAt JY JC (orbitDeriv L v f) y := by
  let e := chartAt L.Y.model y
  let g := f ∘ e.symm
  have hy : y ∈ e.source := mem_chart_source _ _
  have he := mdifferentiable_chart (I := JY) y
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp hf
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.symm.isOpen_inter_preimage ho
  have hdiff : DifferentiableOn ℂ g (e.target ∩ e.symm ⁻¹' U) := by
    intro z hz
    have hd : MDifferentiableAt JY JC f (e.symm z) := hU hz.2
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (hd.comp z (he.mdifferentiableAt_symm hz.1))).differentiableWithinAt
  have ha := MultiComplexRegularity.differentiableOn_analyticOnNhd hopen hdiff (e y)
    ⟨e.map_source hy,show e.symm (e y) ∈ U by rwa [e.left_inv hy]⟩
  have hd := ha.fderiv.differentiableAt.clm_apply (field_diff L v y (e.map_source hy))
  have hd' : MDifferentiableAt JY JC (fun z => fderiv ℂ g z (field L v y z)) (e y) :=
    mdifferentiableAt_iff_differentiableAt.mpr hd
  apply (hd'.comp y (he.mdifferentiableAt hy)).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hy,hf] with z hz hzf
  exact orbitDeriv_chart L v f y z hz hzf

/-- Product rule for the transition function between two affine charts.
The product identity is needed only on the overlap. -/
private theorem section_change (s : L.Y.carrier → ℂ) (hs : s ∈ c.sections)
    (U W : V I →L[ℂ] ℂ) (y : L.Y.carrier)
    (hu : U (c.lift y) ≠ 0) (hw : W (c.lift y) ≠ 0) :
    orbitDeriv L v (fun x => s x / U (c.lift x)) y =
      orbitDeriv L v (fun x => s x / W (c.lift x)) y * (W (c.lift y) / U (c.lift y)) +
      (s y / W (c.lift y)) * orbitDeriv L v (fun x => W (c.lift x) / U (c.lift x)) y := by
  let f := fun x => s x / W (c.lift x)
  let g := fun x => W (c.lift x) / U (c.lift x)
  have h := (orbitDeriv_hasDerivAt L v f y (c.section_diff hs y W hw)).mul
    (orbitDeriv_hasDerivAt L v g y (c.section_diff (c.linear_mem W) y U hu))
  have he : (fun t => s (flow L v t y) / U (c.lift (flow L v t y))) =ᶠ[𝓝 (0 : ℂ)]
      (fun t => f (flow L v t y)) * (fun t => g (flow L v t y)) := by
    have hw₀ : W (c.lift (flow L v 0 y)) ≠ 0 := by rwa [flow_zero]
    filter_upwards [(flow_holomorphic L v y 0).continuousAt.eventually
      ((c.open_nonzero W).eventually_mem hw₀)] with t ht
    simp only [Pi.mul_apply,f,g,← mul_div_assoc,div_mul_cancel₀ _ ht]
  have d := (h.congr_of_eventuallyEq he).deriv
  rw [flow_zero] at d
  exact d

/-- Local coefficients with logarithmic transition law give the
infinitesimal operator on global holomorphic sections. -/
theorem sectionDerivative_of_local (A : (V I →L[ℂ] ℂ) → L.Y.carrier → ℂ)
    (hA : ∀ (U : V I →L[ℂ] ℂ) y, U (c.lift y) ≠ 0 → MDifferentiableAt JY JC (A U) y)
    (hc : ∀ (U W : V I →L[ℂ] ℂ) y, U (c.lift y) ≠ 0 → W (c.lift y) ≠ 0 →
      A W y = A U y + orbitDeriv L v (fun x => W (c.lift x) / U (c.lift x)) y /
        (W (c.lift y) / U (c.lift y))) :
    c.SectionDerivative (flow L v) := by
  let U (y : L.Y.carrier) := innerSL ℂ (c.lift y)
  have hu (y : L.Y.carrier) : U y (c.lift y) ≠ 0 := inner_self_ne_zero.mpr (c.nonzero y)
  refine ⟨U,fun y => -A (U y) y,hu,?_⟩
  intro s hs
  let f (W : V I →L[ℂ] ℂ) (y : L.Y.carrier) := s y / W (c.lift y)
  let T (W : V I →L[ℂ] ℂ) (y : L.Y.carrier) :=
    orbitDeriv L v (f W) y + A W y * f W y
  let r (y : L.Y.carrier) := U y (c.lift y) * T (U y) y
  have glue (W : V I →L[ℂ] ℂ) (y : L.Y.carrier) (hw : W (c.lift y) ≠ 0) :
      r y / W (c.lift y) = T W y := by
    have h := hu y
    unfold r T f
    rw [section_change L c v s hs (U y) W y h hw,hc _ _ _ h hw]
    field_simp
    ring
  refine ⟨r,?_,?_⟩
  · intro y W hw
    have hf : ∀ᶠ z in 𝓝 y, MDifferentiableAt JY JC (f W) z := by
      filter_upwards [(c.open_nonzero W).eventually_mem hw] with z hz
      exact c.section_diff hs z W hz
    have hd := orbitDeriv_holomorphic L v (f W) y hf
    apply (hd.add ((hA W y hw).mul hf.self_of_nhds)).congr_of_eventuallyEq
    filter_upwards [(c.open_nonzero W).eventually_mem hw] with z hz
    exact glue W z hz
  · intro y
    have h := hu y
    have e : (r y + -A (U y) y * s y) / U y (c.lift y) = orbitDeriv L v (f (U y)) y := by
      unfold r T f
      field_simp
      ring
    rw [e]
    exact orbitDeriv_hasDerivAt L v (f (U y)) y (c.section_diff hs y (U y) h)

end NonlinearBKNMorphism.ProjectiveMonodromy
