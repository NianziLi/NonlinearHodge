import ComplexFiberBundle.Geometry.HodgeVariation.ParallelFrameComparison
import ComplexFiberBundle.Geometry.HodgeVariation.DifferentialModuli

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
open private gauge_of_eq from ComplexFiberBundle.Geometry.HodgeVariation.DifferentialModuli

variable {Q E S G ι κ κ₀ η Z : Type*}
  [TopologicalSpace Q] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {A : Atlas Q E S G ι} {j : CurveAtlas S κ} {D : Charts S (Fin 2 → ℝ) κ₀}
  {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}
  {M : LieCharts G} [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

variable {δ Q' E' T ι' κ₀' : Type*} [TopologicalSpace Q'] [TopologicalSpace T]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {A' : Atlas Q' E' T G ι'} {D' : Charts T (Fin 2 → ℝ) κ₀'}
    {j' : CurveAtlas T δ} {v : FixedTensor ι' E' Z}
    {U : FramedAtlas A j H u} {V : FramedAtlas A' j' H v}
    {pr : Principal A D H} {pr' : Principal A' D' H}
    {hg : ComplexSemisimple H e} {a : Connection M S} {b : Connection M T}
    {f₀ : Frame A} {f₁ : Frame A'}
    {p q : κ → ℂ → Z} {p' q' : δ → ℂ → Z}

open private ratio_product ratio_right from ComplexFiberBundle.Geometry.HodgeVariation.ParallelGaugeRatios

/-- A marking and a gauge of the pulled-back transport identify the
two adjoint bundles on the source surface. Each comparison is locally
a product of parallel frame readings with a constant middle factor. -/
theorem marked_parallel_gauge_ratios (α : S ≃ₜ T) (U : FramedAtlas A j H u) (V : FramedAtlas A' j' H v)
    (pr : Principal A D H) (pr' : Principal A' D' H) (hg : ComplexSemisimple H e) (f₀ : Frame A) (f₁ : Frame A')
    (heq : Quot.mk (DeRhamCharts.Gauge M S) a = pullClass M α (Quot.mk _ b)) :
    letI := hg.chartRing
    letI := hg.chartAlgebra
    ∃ E₀ : κ → δ → S → Z ≃ₗ[ℂ] Z,
      (∀ i k x y t, E₀ i k x ⁅y,t⁆ = ⁅E₀ i k x y,E₀ i k x t⁆) ∧
      (∀ i k m n x, x ∈ (j.e i).source → α x ∈ (j'.e k).source →
        x ∈ (j.e m).source → α x ∈ (j'.e n).source → ∀ y,
        E₀ i k x ((V.asAdjoint pr' hg).g k n (α x) y) =
          (U.asAdjoint pr hg).g i m x (E₀ m n x y)) ∧
      ∀ i k z, z ∈ (j.e i).target → α ((j.e i).symm z) ∈ (j'.e k).source →
        let x := (j.e i).symm z
        let ζ := fun w => j'.e k (α ((j.e i).symm w))
        let g := movingRatio U pr a f₀ i x
        let h := movingRatio V pr' b f₁ k (α x)
        ∃ T : Z ≃ₗ[ℂ] Z, ∀ᶠ w in 𝓝 z,
          E₀ i k ((j.e i).symm w) =
            (hg.adjointEquiv (h (ζ w))).symm.trans (T.trans (hg.adjointEquiv (g w))) := by
  let := hg.chartRing
  let := hg.chartAlgebra
  obtain ⟨ξ,hξ⟩ := gauge_of_eq (DeRhamCharts.pullConnection M α b) a heq.symm
  let r := fun i x => U.ratio pr i (f₀.value x)
  let s := fun k x => V.ratio pr' k (f₁.value (α x))
  let t := fun i k x => r i x * ξ x * (s k x)⁻¹
  refine ⟨fun i k x => hg.adjointEquiv (t i k x),fun _ _ _ => hg.adjoint_bracket _,?_,?_⟩
  · intro i k m n x _ _ hm hn y
    have hr : U.ratio pr i (U.sectionAt m x) * r m x = r i x := ratio_product i m x hm
    have hs : V.ratio pr' k (V.sectionAt n (α x)) * s n x = s k x := ratio_product k n (α x) hn
    have hl : t i k x * V.ratio pr' k (V.sectionAt n (α x)) =
        U.ratio pr i (U.sectionAt m x) * t m n x := by
      unfold t
      rw [← hs,mul_inv_rev,mul_assoc (r i x * _),mul_assoc (s n x)⁻¹,inv_mul_cancel,
        mul_one,← mul_assoc,← mul_assoc,hr]
    change adjointAt H e (t i k x) (adjointAt H e (V.ratio pr' k (V.sectionAt n (α x))) y) =
      adjointAt H e (U.ratio pr i (U.sectionAt m x)) (adjointAt H e (t m n x) y)
    rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,
      ← hg.adjoint_product,← hg.adjoint_product,hl]
  · intro i k z hz hk x ζ g h
    refine ⟨hg.adjointEquiv (ξ x),?_⟩
    have hc := (j.e i).continuousAt_symm hz
    have hc' := α.continuous.continuousAt.comp (f := (j.e i).symm) (x := z) hc
    filter_upwards [hc.eventually (hξ x),hc.eventually ((j.e i).open_source.mem_nhds
      ((j.e i).map_target hz)),hc'.eventually ((j'.e k).open_source.mem_nhds hk)] with w hw hi hj
    let y := (j.e i).symm w
    change α ((j.e i).symm w) ∈ (j'.e k).source at hj
    have hr : g w = r i y * a.val x y := ratio_right i y hi _
    have hs : h (ζ w) = s k y * b.val (α x) (α y) := by
      unfold h movingRatio ζ
      rw [(j'.e k).left_inv hj]
      exact ratio_right k (α y) hj _
    have hl : t i k y = g w * ξ x * (h (ζ w))⁻¹ := by
      change ξ y * b.val (α x) (α y) = a.val x y * ξ x at hw
      rw [hr,hs,mul_assoc (r i y),← hw,mul_inv_rev,← mul_assoc,← mul_assoc,
        mul_inv_cancel_right]
    apply LinearEquiv.ext
    intro u₁
    change adjointAt H e (t i k y) u₁ = adjointAt H e (g w)
      (adjointAt H e (ξ x) (adjointAt H e (h (ζ w))⁻¹ u₁))
    rw [hl,hg.adjoint_product,hg.adjoint_product,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
