import NonlinearBKNMorphism.Geometry.Mabuchi.WeakPoissonForDivergence
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveDistributionalLimit

noncomputable section
open Filter
open scoped ContDiff Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] {A : Forms n Y}

/-- A pointwise covector transformation on canonical overlaps holds
for every representative of the transition germ. -/
lemma smoothCovectorChange {α : OneForm n Y} (hα : SmoothCovectorField α)
    (c d : Patch n Y) (z : Coord n) (g : Coord n → Coord n)
    (hz : z ∈ c.dom) (hw : g z ∈ d.dom) (hg : DifferentiableAt ℂ g z)
    (he : ∀ᶠ x in 𝓝 z, c.param x = d.param (g x)) (v : Coord n) :
    α d (g z) (fderiv ℝ g z v) = α c z v := by
  have hi : c.param z ∈ chartSet d := ⟨g z,hw,he.self_of_nhds.symm⟩
  have ht : changeParam c d =ᶠ[𝓝 z] g := by
    filter_upwards [he,hg.continuousAt (d.openDom.mem_nhds hw)] with x hx hdx
    change reader d (c.param x) = _
    rw [hx]
    exact (Classical.choose_spec (patchInverse d)).1 _ hdx
  have h := hα.2 c d (allPatchesSmooth c) (allPatchesSmooth d) z hz hi v
  rwa [ht.self_of_nhds, ht.fderiv_eq] at h

private lemma apply_inverse_form {B : Bilinear n} (hB : B.IsInvertible)
    (p : Coord n →L[ℝ] ℝ) : B (ContinuousLinearMap.inverse B p) = p := by
  obtain ⟨e,rfl⟩ := hB
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply p

/-- The real symplectic dual of a smooth one-form is a smooth field in
the Poisson construction. Its chart coefficients are extended by zero
outside the chart. No holomorphicity of the field is required. -/
theorem smoothCovectorDual (hA : Kahler A) (α : OneForm n Y) (hα : SmoothCovectorField α) :
    ∃ V : poissonFields n Y,
      (∀ c z, z ∈ c.dom → ContDiffAt ℝ ∞ (V.val c) z) ∧
      ∀ c z, z ∈ c.dom → A c z (V.val c z) = α c z := by
  let W := fun (c : Patch n Y) (z : Coord n) => ContinuousLinearMap.inverse (A c z) (α c z)
  have hp (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) : A c z (W c z) = α c z :=
    apply_inverse_form (kahler_invertible hA c hz) _
  have hs (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) : ContDiffAt ℝ ∞ (W c) z := by
    have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (A c z) :=
      (kahler_invertible hA c hz).contDiffAt_map_inverse
    exact (hi.comp z ((hA.1 c).1.contDiffAt (c.openDom.mem_nhds hz))).clm_apply
      (hα.1 c (allPatchesSmooth c) z hz)
  have hl : PoissonFieldLaw W := by
    intro c d z g hz hw hg he
    let D := fderiv ℝ g z
    have hD (v w : Coord n) : A c z v w = A d (g z) (D v) (D w) :=
      hA.2 c d z g hz hw hg he v w
    have hinj : Function.Injective D.toLinearMap := by
      intro v w hvw
      change D v = D w at hvw
      by_contra hne
      have hpos := ((hA.1 c).2.2 z hz).2.2.1 (v - w) (sub_ne_zero.mpr hne)
      rw [hD, map_sub D, hvw, sub_self, map_zero] at hpos
      exact (lt_irrefl (0 : ℝ)) hpos
    have hsur : Function.Surjective D := LinearMap.injective_iff_surjective.mp hinj
    apply (kahler_invertible hA d hw).injective
    rw [hp d _ hw]
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := hsur w
    change A d (g z) (D (W c z)) (D v) = α d (g z) (D v)
    rw [← hD, hp c z hz]
    exact (smoothCovectorChange hα c d z g hz hw hg he v).symm
  have hc (c : Patch n Y) : ContinuousOn (W c) c.dom :=
    fun z hz => (hs c z hz).continuousAt.continuousWithinAt
  refine ⟨poissonFieldOf W hl hc, ?_, ?_⟩
  · intro c z hz
    apply (hs c z hz).congr_of_eventuallyEq
    filter_upwards [c.openDom.mem_nhds hz] with w hw
    exact poissonFieldOf_apply W hl hc c w hw
  · intro c z hz
    rw [poissonFieldOf_apply W hl hc c z hz, hp c z hz]

end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
end
