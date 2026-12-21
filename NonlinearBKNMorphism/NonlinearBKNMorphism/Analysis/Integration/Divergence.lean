import NonlinearBKNMorphism.Analysis.Integration.Stokes
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Stokes for the divergence of a global vector field

In a chart with volume density r, the local formula is
`div V = (1/r) ∑ⱼ ∂ⱼ(r Vʲ)`. The chart Jacobian in `DensityChart` is
the reciprocal of r. We differentiate the cutoff products and cancel
all cross terms by evaluating the differential of ∑ᵢ χᵢ = 1 on the same
tangent vector. No charts of the localized divergence are supplied.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory Measure Filter
open scoped Manifold Topology
variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace E S]
    (μ : Measure S) (ν : Measure E)

/-- A finite volume atlas subordinate to a differentiable partition of
unity. The local representatives of the weights are compactly supported
inside the coordinate ranges. The atlas does not depend on a vector field. -/
structure VolumeAtlas where
  count : ℕ
  dim : ℕ
  basis : Module.Basis (Fin dim) ℝ E
  patch : Fin count → DensityChart μ ν
  chart_diff : ∀ i s, s ∈ (patch i).chart.source →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (patch i).chart s
  inverse_diff : ∀ i y, y ∈ (patch i).chart.target →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (patch i).chart.symm y
  weight : Fin count → S → ℝ
  nonneg : ∀ i s, 0 ≤ weight i s
  partition : ∀ s, ∑ i, weight i s = 1
  subordinate : ∀ i, tsupport (weight i) ⊆ (patch i).chart.source
  cutoff : Fin count → E → ℝ
  regular : ∀ i, ContDiff ℝ 1 (cutoff i)
  compact : ∀ i, HasCompactSupport (cutoff i)
  inside : ∀ i, tsupport (cutoff i) ⊆ (patch i).chart.target
  represents : ∀ i s, s ∈ (patch i).chart.source →
    weight i s = cutoff i ((patch i).chart s)

namespace VolumeAtlas
variable {μ ν} (A : VolumeAtlas μ ν)
    (V : (s : S) → TangentSpace 𝓘(ℝ, E) s)

/-- Coordinate vector obtained by pushing forward the given tangent vector. -/
def coordVector (i : Fin A.count) (s : S) : E :=
  mvfderiv 𝓘(ℝ, E) (A.patch i).chart s (V s)

/-- Volume-weighted component on the chart. Values outside the chart are
never differentiated unless multiplied by a cutoff vanishing there. -/
def weighted (i : Fin A.count) (j : Fin A.dim) (y : E) : ℝ :=
  let s := (A.patch i).chart.symm y
  A.basis.repr (A.coordVector V i s) j / (A.patch i).jac s

/-- Local divergence, before any partition of unity is introduced. -/
def divIn (i : Fin A.count) (s : S) : ℝ :=
  (A.patch i).jac s * ∑ j, fderiv ℝ (A.weighted V i j) ((A.patch i).chart s) (A.basis j)

/-- The assertion is pointwise in each chart. It has no integral hypothesis. -/
structure HasDivergence (ρ : S → ℝ) : Prop where
  regular : ∀ i j y, y ∈ (A.patch i).chart.target →
    ContDiffAt ℝ 1 (A.weighted V i j) y
  formula : ∀ i s, s ∈ (A.patch i).chart.source → ρ s = A.divIn V i s

theorem evaluated (i : Fin A.count) (j : Fin A.dim) (s : S)
    (hs : s ∈ (A.patch i).chart.source) :
    (A.patch i).jac s * A.weighted V i j ((A.patch i).chart s) =
      A.basis.repr (A.coordVector V i s) j := by
  simp only [weighted, (A.patch i).chart.left_inv hs]
  exact mul_div_cancel₀ _ ((A.patch i).positive s hs).ne'

private theorem weight_germ (i : Fin A.count) (s : S) (hs : s ∈ (A.patch i).chart.source) :
    A.weight i =ᶠ[𝓝 s] A.cutoff i ∘ (A.patch i).chart := by
  filter_upwards [(A.patch i).chart.open_source.mem_nhds hs] with t ht
  exact A.represents i t ht

private theorem off_patch (i : Fin A.count) (s : S) (hs : s ∉ (A.patch i).chart.source) :
    A.weight i =ᶠ[𝓝 s] fun _ => 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun ht => hs (A.subordinate i ht))

theorem weight_diff (i : Fin A.count) (s : S) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (A.weight i) s := by
  by_cases hs : s ∈ (A.patch i).chart.source
  · have hd := (A.regular i).differentiable one_ne_zero ((A.patch i).chart s)
    exact ((mdifferentiableAt_iff_differentiableAt.mpr hd).comp s
      (A.chart_diff i s hs)).congr_of_eventuallyEq (A.weight_germ i s hs)
  · exact mdifferentiableAt_const.congr_of_eventuallyEq (A.off_patch i s hs)

theorem weight_chain (i : Fin A.count) (s : S) (hs : s ∈ (A.patch i).chart.source) :
    mvfderiv 𝓘(ℝ, E) (A.weight i) s (V s) =
      fderiv ℝ (A.cutoff i) ((A.patch i).chart s) (A.coordVector V i s) := by
  have hd := (A.regular i).differentiable one_ne_zero ((A.patch i).chart s)
  have he := (A.weight_germ i s hs).mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ))
  rw [mfderiv_comp s (mdifferentiableAt_iff_differentiableAt.mpr hd)
    (A.chart_diff i s hs), mfderiv_eq_fderiv] at he
  exact DFunLike.congr_fun he (V s)

theorem cross_sum (s : S) :
    ∑ i, mvfderiv 𝓘(ℝ, E) (A.weight i) s (V s) = 0 := by
  have h (t : Finset (Fin A.count)) :
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (∑ i ∈ t, A.weight i) s ∧
      mvfderiv 𝓘(ℝ, E) (∑ i ∈ t, A.weight i) s (V s) =
        ∑ i ∈ t, mvfderiv 𝓘(ℝ, E) (A.weight i) s (V s) := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, mvfderiv_zero, zero_apply]
      exact ⟨mdifferentiableAt_const, trivial⟩
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        mvfderiv_add (A.weight_diff i s) ih.1, add_apply, ih.2]
      exact ⟨(A.weight_diff i s).add ih.1, rfl⟩
  have h1 : ∑ i, A.weight i = fun _ => (1 : ℝ) := by
    funext x
    rw [Finset.sum_apply]
    exact A.partition x
  rw [← (h Finset.univ).2, h1, mvfderiv_const, zero_apply]

def localizedComponent (i : Fin A.count) (j : Fin A.dim) (y : E) : ℝ :=
  A.cutoff i y * A.weighted V i j y

variable {A V} {ρ : S → ℝ}

theorem HasDivergence.component_regular (h : A.HasDivergence V ρ) (i : Fin A.count)
    (j : Fin A.dim) : ContDiff ℝ 1 (A.localizedComponent V i j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ (A.patch i).chart.target
  · exact (A.regular i).contDiffAt.mul (h.regular i j y hy)
  · have hz := notMem_tsupport_iff_eventuallyEq.mp
      (show y ∉ tsupport (A.cutoff i) from fun ht => hy (A.inside i ht))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hz] with z hz
    simp [localizedComponent, hz]

/-- Differentiation after localization contributes exactly the derivative
of the partition weight against the original global vector field. -/
theorem HasDivergence.product (h : A.HasDivergence V ρ)
    (i : Fin A.count) (s : S) :
    (∑ j, (A.patch i).jac s *
      fderiv ℝ (A.localizedComponent V i j) ((A.patch i).chart s) (A.basis j)) =
      A.weight i s * ρ s + mvfderiv 𝓘(ℝ, E) (A.weight i) s (V s) := by
  by_cases hs : s ∈ (A.patch i).chart.source
  · have term (j : Fin A.dim) :
        (A.patch i).jac s *
          fderiv ℝ (A.localizedComponent V i j) ((A.patch i).chart s) (A.basis j) =
        A.weight i s * ((A.patch i).jac s *
          fderiv ℝ (A.weighted V i j) ((A.patch i).chart s) (A.basis j)) +
        A.basis.repr (A.coordVector V i s) j *
          fderiv ℝ (A.cutoff i) ((A.patch i).chart s) (A.basis j) := by
      have hr := (h.regular i j _ ((A.patch i).chart.map_source hs)).differentiableAt one_ne_zero
      unfold localizedComponent
      rw [fderiv_fun_mul ((A.regular i).differentiable one_ne_zero _) hr,
        add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, A.represents i s hs, ← A.evaluated V i j s hs]
      ring
    have cross := congrArg (fderiv ℝ (A.cutoff i) ((A.patch i).chart s))
      (A.basis.sum_repr (A.coordVector V i s))
    simp only [_root_.map_sum, _root_.map_smul, smul_eq_mul] at cross
    simp only [term, Finset.sum_add_distrib, ← Finset.mul_sum, cross]
    rw [h.formula i s hs, A.weight_chain V i s hs]
    rfl
  · have germ := A.off_patch i s hs
    have hzero : mvfderiv 𝓘(ℝ, E) (A.weight i) s (V s) = 0 := by
      have he := germ.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ))
      rw [mfderiv_const] at he
      exact DFunLike.congr_fun he (V s)
    simp [(A.patch i).outside s hs, germ.eq_of_nhds, hzero]

/-- Construct all chart coefficients of the exact top form, including
their support and smoothness, directly from the field and the atlas. -/
theorem HasDivergence.localized (h : A.HasDivergence V ρ) :
    LocalizedDifferential μ ν ρ := by
  let I := Fin A.count × Fin A.dim
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun k => A.patch (e k).1,
    fun k => A.localizedComponent V (e k).1 (e k).2, fun k => A.basis (e k).2,
    fun _ => h.component_regular _ _, fun k => (A.compact (e k).1).mul_right,
    fun k => tsupport_mul_subset_left.trans (A.inside (e k).1), ?_⟩
  intro s
  let f : I → ℝ := fun ij => (A.patch ij.1).jac s *
    fderiv ℝ (A.localizedComponent V ij.1 ij.2) ((A.patch ij.1).chart s) (A.basis ij.2)
  change ρ s = ∑ k, f (e k)
  rw [e.sum_comp f, Fintype.sum_prod_type]
  simp only [f, h.product, Finset.sum_add_distrib, ← Finset.sum_mul,
    A.partition, A.cross_sum, one_mul, add_zero]

theorem HasDivergence.stokes [BorelSpace E] [FiniteDimensional ℝ E] [IsAddHaarMeasure ν]
    (h : A.HasDivergence V ρ) :
    Integrable ρ μ ∧ (∫ s, ρ s ∂μ) = 0 :=
  localized_stokes μ ν h.localized

end VolumeAtlas
end NonlinearBKNMorphism.Bochner
