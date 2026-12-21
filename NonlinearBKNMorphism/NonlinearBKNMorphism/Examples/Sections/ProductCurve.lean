import NonlinearBKNMorphism.Geometry.Correspondence.Integral
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Product fibrations over compact curves

Example 4.15, including the zero criterion. The integral is computed
from the Hermitian area density of the pullback in the chosen charts.
The argument works for arbitrary connected compact complex curves and
positive Hermitian weights. No degree formula from covering theory is
used in the vanishing argument.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.ProductCurve
open scoped Manifold
open Filter Topology MeasureTheory

variable {M N : Type*}
  [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) 1 N]
  {f : M → N}

local notation "J" => 𝓘(ℂ, ℂ)

/-- We first prove local constancy as a statement about manifold
derivatives, so the fiber map need not admit a global affine chart. -/
theorem locally_constant (hf : MDifferentiable J J f)
    (hz : ∀ x, mfderiv J J f x = 0) : IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  let e := chartAt ℂ x
  let w := chartAt ℂ (f x)
  let g : ℂ → ℂ := w ∘ f ∘ e.symm
  let U := e.target ∩ (f ∘ e.symm) ⁻¹' w.source
  have hx : x ∈ e.source := mem_chart_source _ _
  have hw : f x ∈ w.source := mem_chart_source _ _
  have hu : U ∈ 𝓝 (e x) := by
    apply inter_mem (e.open_target.mem_nhds (e.map_source hx))
    have hu : ContinuousAt (f ∘ e.symm) (e x) :=
      hf.continuous.continuousAt.comp (e.symm.continuousAt (e.map_source hx))
    exact hu.preimage_mem_nhds (w.open_source.mem_nhds (by simpa only [Function.comp_apply, e.left_inv hx] using hw))
  have hg (z : ℂ) (hz' : z ∈ U) : DifferentiableAt ℂ g z ∧ fderiv ℂ g z = 0 := by
    have he : MDifferentiableAt J J e.symm z :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hz'.1
    have he' : MDifferentiableAt J J (f ∘ e.symm) z := (hf _).comp z he
    have hw' : MDifferentiableAt J J w (f (e.symm z)) :=
      mdifferentiableAt_atlas (chart_mem_atlas _ _) hz'.2
    refine ⟨mdifferentiableAt_iff_differentiableAt.mp (hw'.comp z he'), ?_⟩
    have h : mfderiv J J g z = 0 := by
      dsimp only [g]
      rw [mfderiv_comp z hw' he', mfderiv_comp z (hf _) he, hz]
      simp
    rw [mfderiv_eq_fderiv] at h
    exact h
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hu
  have hd : DifferentiableOn ℂ g (Metric.ball (e x) r) :=
    fun z h => (hg z (hrU h)).1.differentiableWithinAt
  have hzero : Set.EqOn (fderiv ℂ g) 0 (Metric.ball (e x) r) :=
    fun z h => (hg z (hrU h)).2
  filter_upwards [e.open_source.mem_nhds hx,
    (e.continuousAt hx).preimage_mem_nhds (Metric.ball_mem_nhds (e x) hr)] with y hy hball
  have eq := Metric.isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball (e x) r).isPreconnected hd hzero
    (show e y ∈ Metric.ball (e x) r from hball) (Metric.mem_ball_self hr)
  have hs : f (e.symm (e y)) ∈ w.source := (hrU hball).2
  simp only [g, Function.comp_apply, e.left_inv hy, e.left_inv hx] at eq hs
  exact w.injOn hs hw eq

def derivative (f : M → N) (x : M) : ℂ →L[ℂ] ℂ := mfderiv J J f x

/-- In a complex line the area dilation is the squared norm of the
complex-linear derivative times the ratio of the two metric weights. -/
def areaDensity (f : M → N) (weight : M → ℝ) (x : M) : ℝ :=
  weight x * ‖derivative f x‖ ^ 2

/-- The flat operator for the product connection with θ=0. -/
def FlatSection (f : M → N) : Prop := ∀ x, mfderiv J J f x = 0

variable [PreconnectedSpace M] [Nonempty M]

theorem flat_iff_constant (hf : MDifferentiable J J f) :
    FlatSection f ↔ ∃ y, ∀ x, f x = y := by
  constructor
  · obtain ⟨x⟩ := ‹Nonempty M›
    intro hz
    exact ⟨f x, fun y => (locally_constant hf hz).apply_eq_of_preconnectedSpace y x⟩
  · rintro ⟨y, hy⟩
    have h : f = fun _ => y := funext hy
    rw [h]
    exact fun x => mfderiv_const

variable [MeasurableSpace M] [OpensMeasurableSpace M] [CompactSpace M]

/-- The area integral is nonnegative. Its vanishing forces the
holomorphic section to be flat, or equivalently constant in the fiber. -/
theorem product_vanishing (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] (hf : MDifferentiable J J f)
    (weight : M → ℝ) (hw : ∀ x, 0 < weight x) (hc : Continuous (areaDensity f weight)) :
    0 ≤ (∫ x, areaDensity f weight x ∂μ) ∧
    ((∫ x, areaDensity f weight x ∂μ) = 0 ↔ ∃ y, ∀ x, f x = y) := by
  have nn : ∀ x, 0 ≤ areaDensity f weight x := fun x =>
    mul_nonneg (hw x).le (sq_nonneg _)
  refine ⟨integral_nonneg nn, ?_⟩
  rw [← flat_iff_constant hf]
  constructor
  · intro h x
    have hx := integral_vanish hc nn h x
    have hs := (mul_eq_zero.mp hx).resolve_left (hw x).ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · intro h
    have he : ∀ x, derivative f x = 0 := h
    simp [areaDensity, he]

end NonlinearBKNMorphism.Examples.ProductCurve
