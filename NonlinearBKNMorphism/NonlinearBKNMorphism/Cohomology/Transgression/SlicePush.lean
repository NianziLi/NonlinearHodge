import NonlinearBKNMorphism.Cohomology.Transgression.GlobalTransgression
import NonlinearBKNMorphism.Cohomology.Sections.PowerOrientation
import NonlinearBKNMorphism.Geometry.Subfibrations.SliceChart

/-!
# The chart integral on a compact complex fiber

Restricting a product chart to a fiber gives a smooth real chart.
The absolute coefficient of the vertical power in that chart is
exactly the density of the measure induced by the Hermitian form.
The partition of unity then recovers the integral on the fiber.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

open Set MeasureTheory Filter Coupling.Global MetricTensor
open scoped Manifold ContDiff Topology

variable {B V X S Y : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [FiniteDimensional ℂ V] [TopologicalSpace X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace Y] [ChartedSpace V Y]
    [IsManifold 𝓘(ℂ,V) 1 Y] [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace V]
    {μ : Measure X} {τ : Measure B} {ν : Measure V} {f : X → S}
    {q : OpenPartialHomeomorph S B} {s : S}
    {O : Subfibrations.TwoForm (B × V) X}
    (P : SubmersionAtlas μ τ ν f q) (F : FiberSlice V Y f s O)
    (e : Module.Basis (Fin (2 * Module.finrank ℂ V)) ℝ V)

local instance : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V
local instance : IsManifold 𝓘(ℝ,V) ∞ Y := Graphs.realBaseSmooth V Y
local notation "m" => Module.finrank ℂ V

omit [ChartedSpace B S] in
/-- At the point of the slice chart the metric density is exactly
the coefficient of the positively oriented power. -/
theorem slice_density (i : Fin P.count) (C : F.SliceChart (P.patch i).chart q)
    (y : Y) (hy : y ∈ C.r.source) :
    P.volumeCoeff e O O i ((P.patch i).chart (F.incl y)) =
      (baseMetric F.omega F.positive).chartDensity e m C.r y := by
  let c := (P.patch i).chart
  let x := F.incl y
  have hx : x ∈ c.source := by rwa [C.source] at hy
  let v := chartInverse C.r y ∘ e
  have hc (j : Fin (2*m)) : D (B × V) (B × V) c.symm (c x) (0,e j) =
      D V (B × V) F.incl y (v j) := by
    rw [← C.velocity (P.forward i) y hy (e j)]
    exact chartInverse_forward c (P.forward i) (P.inverse i) x hx _
  have hd : P.verticalCoeff e O i (c x) = exteriorPower m (val F.omega y) v := by
    change exteriorPower m ((val O (c.symm (c x))).compContinuousLinearMap
      (D (B × V) (B × V) c.symm (c x))) (fun j => (0,e j)) =
        exteriorPower m ((val O x).compContinuousLinearMap (D V (B × V) F.incl y)) v
    rw [c.left_inv hx, exteriorPower_comp, exteriorPower_comp,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    exact congrArg _ (funext hc)
  have hu := unitaryFrame_spec F.omega F.positive
  change Real.sign (P.verticalCoeff e O i (c x)) * P.verticalCoeff e O i (c x) = _
  have sign_abs (r : ℝ) : Real.sign r * r = |r| := by
    rcases lt_trichotomy r 0 with h | h | h
    · rw [Real.sign_of_neg h,neg_one_mul,abs_of_neg h]
    · rw [h,mul_zero,abs_zero]
    · rw [Real.sign_of_pos h,one_mul,abs_of_pos h]
  rw [sign_abs,hd,exteriorPower_unitary hu,wedgeEval_eq_gram F.positive hu]
  unfold chartDensity
  congr 4
  ext a b
  rw [LinearMap.BilinForm.toMatrix_apply]
  rfl

variable [T2Space X] [CompactSpace Y] [Nonempty Y]
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f) (hs : s ∈ q.source)

include hf hs

omit [FiniteDimensional ℝ B] in
theorem exists_slice (i : Fin P.count) : Nonempty (F.SliceChart (P.patch i).chart q) := by
  let c := (P.patch i).chart
  let U := f ⁻¹' q.source
  have ho : IsOpen U := q.open_source.preimage hf.continuous
  have hfwd : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ (c.restr U) (c.restr U).source :=
    (P.forward i).mono (fun _ h => h.1)
  have hbwd : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ (c.restr U).symm (c.restr U).target :=
    (P.inverse i).mono (fun _ h => h.1)
  obtain ⟨C⟩ := F.exists_local_slice (c.restr U) q hs hfwd hbwd
    (fun x hx => (show x ∈ U from interior_subset hx.2)) (fun x hx => P.projects i x hx.1)
  refine ⟨C.r,?_,?_,C.reads,C.forward,C.inverse⟩
  · rw [C.source,c.restr_source' U ho]
    ext y
    exact ⟨fun h => h.1,fun h => ⟨h,show f (F.incl y) ∈ q.source by rwa [F.projects]⟩⟩
  · rw [C.target,c.restr_target,ho.interior_eq]
    ext z
    refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    change f (c.symm (q s,z)) ∈ q.source
    rw [P.inverse_projects i h (q.map_source hs),q.left_inv hs]
    exact hs

variable [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {e}
    {Q : SubmersionAtlas μ τ e.addHaar f q}
    {h : Fin Q.count → B × V → ℝ} (hh : Q.RegularCoeff h)
    (a : Y → ℝ) (he : ∀ i y, F.incl y ∈ (Q.patch i).chart.source →
      h i ((Q.patch i).chart (F.incl y)) =
        Q.volumeCoeff e O O i ((Q.patch i).chart (F.incl y)) * a y)

include he hh

private theorem integrate_patch (i : Fin Q.count) :
    Integrable (fun y => Q.weight i (F.incl y) * a y) F.measure ∧
    (∫ y, Q.weight i (F.incl y) * a y ∂F.measure) =
      slice e.addHaar (Q.localize h i) (q s) := by
  obtain ⟨C⟩ := Q.exists_slice F hf hs i
  let g := baseMetric F.omega F.positive
  let J := g.chartInverseDensity e m C.r C.forward C.inverse
  let t := fun z => Q.localize h i (q s,z)
  have ht : tsupport t ⊆ C.r.target := by
    rw [C.target]
    intro z hz
    exact (Q.localize_supported h i).2 (tsupport_comp_subset_preimage (Q.localize h i)
      (continuous_const.prodMk continuous_id) hz)
  have hc : Continuous t := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (hh.localize i (q s,z) (q.map_source hs)).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)
  have hk : HasCompactSupport t := slice_compact_of_compact (Q.localize_supported h i).1 (q s)
  have eq : (fun y => C.r.source.indicator J.J y * t (C.r y)) =
      fun y => Q.weight i (F.incl y) * a y := by
    funext y
    by_cases hy : y ∈ C.r.source
    · have hx : F.incl y ∈ (Q.patch i).chart.source := by rwa [C.source] at hy
      rw [indicator_of_mem hy]
      unfold J t localize
      rw [chartInverseDensity_J,← C.reads y hy, Q.cutoff_eq i _ hx, he i y hx,
        Q.slice_density F e i C y hy, mul_left_comm (Q.weight i _)]
      exact inv_mul_cancel_left₀ (g.chartDensity_pos e m C.r C.forward C.inverse y hy).ne' _
    · have hz : Q.weight i (F.incl y) = 0 := by
        by_contra hn
        apply hy
        rw [C.source]
        exact Q.support i (subset_tsupport _ hn)
      rw [indicator_of_notMem hy, zero_mul,hz,zero_mul]
  have p := J.changeOfVariables t hc hk ht
  rw [eq] at p
  rw [F.metric_measure, g.volume_basis (Module.finBasis ℝ V) m e]
  exact p

/-- If a chart integrand agrees with a scalar times the positive fiber
volume coefficient, it integrates to the ordinary integral of that
scalar. Integrability on the fiber follows from the chart regularity. -/
theorem fiberIntegral_slice :
    Integrable a F.measure ∧ Q.fiberIntegral h (q s) = ∫ y, a y ∂F.measure := by
  let u := fun i y => Q.weight i (F.incl y) * a y
  have hu (i : Fin Q.count) : Integrable (u i) F.measure :=
    (integrate_patch F hf hs hh a he i).1
  have ha : (fun y => ∑ i, u i y) = a := by
    funext y
    have hp : f (F.incl y) ∈ q.source := by rwa [F.projects]
    simp only [u,← Finset.sum_mul,Q.partition _ hp,one_mul]
  refine ⟨ha ▸ integrable_finsetSum _ (fun i _ => hu i),?_⟩
  have ht := integral_finsetSum Finset.univ (fun i _ => hu i)
  rw [ha] at ht
  rw [ht]
  unfold fiberIntegral integrate
  refine Finset.sum_congr rfl ?_
  intro i _
  exact (integrate_patch F hf hs hh a he i).2.symm

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

