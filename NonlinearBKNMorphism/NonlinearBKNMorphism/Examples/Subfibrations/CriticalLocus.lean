import NonlinearBKNMorphism.Examples.Subfibrations.FiniteCurveMap
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The critical locus in Example 5.28

An open holomorphic map of Riemann surfaces cannot have locally
vanishing derivative in any pair of charts. The isolated zero principle
for the derivative gives regularity in a punctured neighborhood of every
point. Compactness then makes the entire critical set finite.
-/

open Set Filter Topology
open scoped Manifold
namespace NonlinearBKNMorphism.Subexamples.MultiSection

private theorem chart_regular_punctured {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (ho : 𝓝 (f z) ≤ map f (𝓝 z)) :
    ∀ᶠ w in 𝓝[≠] z, fderiv ℂ f w ≠ 0 := by
  apply hf.fderiv.eventually_eq_zero_or_eventually_ne_zero.resolve_left
  intro hz
  have hloc : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w :=
    Complex.analyticAt_iff_eventually_differentiableAt.mp hf
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hloc.and hz)
  have hd : DifferentiableOn ℂ f (Metric.ball z r) :=
    fun _ hw => (hsub hw).1.differentiableWithinAt
  have he : EqOn (fderiv ℂ f) 0 (Metric.ball z r) := fun _ hw => (hsub hw).2
  have hc : ∀ᶠ w in 𝓝 z, f w = f z := by
    filter_upwards [Metric.ball_mem_nhds z hr] with w hw
    exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero
      (convex_ball z r).isPreconnected hd he hw (Metric.mem_ball_self hr)
  have hs : {f z} ∈ 𝓝 (f z) := ho hc
  have hi : f z ∈ interior ({f z} : Set ℂ) := mem_interior_iff_mem_nhds.mpr hs
  rw [interior_singleton] at hi
  exact hi

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) 1 M]
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    {π : M → S}

/-- Each point has a neighborhood whose other points are regular. -/
theorem curve_regular_punctured [ConnectedSpace M] [T2Space S]
    (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (hne : ∃ x y, π x ≠ π y) (x : M) :
    ∀ᶠ y in 𝓝[≠] x, mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π y ≠ 0 := by
  let a := chartAt ℂ x
  let b := chartAt ℂ (π x)
  let f : ℂ → ℂ := b ∘ π ∘ a.symm
  have ha : x ∈ a.source := mem_chart_source _ _
  have hb : π x ∈ b.source := mem_chart_source _ _
  have hnear : ∀ᶠ y in 𝓝 x, π y ∈ b.source :=
    hπ.continuous.continuousAt (b.open_source.mem_nhds hb)
  have hop : 𝓝 (f (a x)) ≤ map f (𝓝 (a x)) := by
    have he : f (a x) = b (π x) := by simp only [f, Function.comp_apply, a.left_inv ha]
    rw [he, ← b.map_nhds_eq hb]
    unfold f
    rw [← map_map, ← map_map, a.symm_map_nhds_eq ha]
    exact map_mono ((curve_map_open_discrete hπ hne).1.nhds_le x)
  have da (z : ℂ) (hz : z ∈ a.target) :
      MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) a.symm z :=
    (mdifferentiable_chart (I := 𝓘(ℂ,ℂ)) x).mdifferentiableAt_symm hz
  have db (z : ℂ) (hz : π (a.symm z) ∈ b.source) :
      MDifferentiableAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) b (π (a.symm z)) :=
    (mdifferentiable_chart (I := 𝓘(ℂ,ℂ)) (π x)).mdifferentiableAt hz
  have hf : AnalyticAt ℂ f (a x) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [a.open_target.mem_nhds (a.map_source ha),
      (a.tendsto_symm ha).eventually hnear] with z hz hw
    exact (((db z hw).comp (a.symm z) (hπ _)).comp z (da z hz)).differentiableAt
  have hzero (z : ℂ) (hz : z ∈ a.target) (hw : π (a.symm z) ∈ b.source)
      (h : mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π (a.symm z) = 0) : fderiv ℂ f z = 0 := by
    have he : mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) f z = 0 := by
      unfold f
      rw [mfderiv_comp z (db z hw) ((hπ _).comp z (da z hz)),
        mfderiv_comp z (hπ _) (da z hz), h]
      ext
      simp
    rw [mfderiv_eq_fderiv] at he
    exact he
  have hiso := eventually_nhdsWithin_iff.mp (chart_regular_punctured hf hop)
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [a.open_source.mem_nhds ha, hnear, (a.continuousAt ha).eventually hiso]
    with y hy hw h
  intro hn hd
  apply h (fun he => hn (a.injOn hy ha he))
  apply hzero (a y) (a.map_source hy)
  · rwa [a.left_inv hy]
  · rwa [a.left_inv hy]

/-- A nonconstant holomorphic map from a compact connected Riemann
surface has only finitely many critical points. -/
theorem finite_critical_points [T2Space M] [CompactSpace M] [ConnectedSpace M] [T2Space S]
    (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (hne : ∃ x y, π x ≠ π y) :
    {x : M | mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π x = 0}.Finite := by
  let C := {x : M | mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π x = 0}
  have hc : IsClosed C ∧ IsDiscrete C := isClosed_and_discrete_iff.mpr
    fun x => Filter.disjoint_principal_right.mpr (curve_regular_punctured hπ hne x)
  exact hc.1.isCompact.finite hc.2

end NonlinearBKNMorphism.Subexamples.MultiSection
