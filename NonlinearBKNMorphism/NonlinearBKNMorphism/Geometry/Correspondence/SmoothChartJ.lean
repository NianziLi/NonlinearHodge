import NonlinearBKNMorphism.Geometry.Correspondence.ProjectedFrames
import NonlinearBKNMorphism.Geometry.Correspondence.FormContinuity
import NonlinearBKNMorphism.Analysis.Bochner.SubordinateAtlas
import NonlinearBKNMorphism.Analysis.Integration.BalancedSmooth

/-!
# The transported complex structure in smooth real coordinates

On an overlap with a preferred complex chart the transported complex
structure is conjugate to multiplication by i by the ordinary coordinate
derivatives. Thus the smoothness needed for the pushforward metric
holds even if the volume chart on the base is only real smooth.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.FiberBlocks

open Filter MeasureTheory Coupling.Global
open scoped Manifold ContDiff Topology

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S

/-- The real manifold derivative of a complex chart is complex linear
at every point of its source. -/
theorem chartAt_deriv_I (s t : S) (ht : t ∈ (chartAt B s).source) (u : B) :
    D B B (chartAt B s) t (Complex.I • u) = Complex.I • D B B (chartAt B s) t u := by
  let c := chartAt B s
  have hc : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) c t :=
    (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds ht)).mdifferentiableAt one_ne_zero
  have hr : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) c t :=
    (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds ht)).mdifferentiableAt one_ne_zero
  have hd := hc.differentiableWithinAt_writtenInExtChartAt
  have rangeC : Set.range (𝓘(ℂ,B) : B → B) = Set.univ := Set.range_id
  have rangeR : Set.range (𝓘(ℝ,B) : B → B) = Set.univ := Set.range_id
  rw [rangeC, differentiableWithinAt_univ] at hd
  have eq : D B B c t =
      (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ,B) 𝓘(ℂ,B) t c)
        (extChartAt 𝓘(ℂ,B) t t)).restrictScalars ℝ := by
    unfold D mfderiv
    rw [ite_eq_left hr, rangeR, fderivWithin_univ]
    exact (hd.hasFDerivAt.restrictScalars ℝ).fderiv
  change D B B c t (Complex.I • u) = Complex.I • D B B c t u
  rw [eq]
  exact map_smul (fderiv ℂ (writtenInExtChartAt 𝓘(ℂ,B) 𝓘(ℂ,B) t c)
    (extChartAt 𝓘(ℂ,B) t t)) Complex.I u

variable [MeasurableSpace B] [MeasurableSpace S]
    {σ : Measure S} {τ : Measure B} {A : VolumeAtlas σ τ}

/-- The chart formula on the full intersection with a fixed preferred chart. -/
theorem chartJ_overlap (i : Fin A.count)
    (s : S) (z : B) (hz : z ∈ (A.patch i).chart.target)
    (ht : (A.patch i).chart.symm z ∈ (chartAt B s).source) :
    let c := (A.patch i).chart
    let k := chartAt B s
    chartJ A i (c.symm z) =
      (fderiv ℝ (c ∘ k.symm) (k (c.symm z))).comp
        ((Complex.I • ContinuousLinearMap.id ℝ B).comp (fderiv ℝ (k ∘ c.symm) z)) := by
  let c := (A.patch i).chart
  let k := chartAt B s
  let t := c.symm z
  have h₁ : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) k t :=
    (contMDiffOn_chart.contMDiffAt (k.open_source.mem_nhds ht)).mdifferentiableAt one_ne_zero
  have h₂ : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) k.symm (k t) :=
    (contMDiffOn_chart_symm.contMDiffAt
      (k.open_target.mem_nhds (k.map_source ht))).mdifferentiableAt one_ne_zero
  have h₃ : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) c (k.symm (k t)) := by
    rw [k.left_inv ht]
    exact A.chart_diff i _ (c.map_target hz)
  have fwd (v : B) : D B B c t v = fderiv ℝ (c ∘ k.symm) (k t) (D B B k t v) := by
    have eq : c =ᶠ[𝓝 t] (c ∘ k.symm) ∘ k :=
      (k.open_source.eventually_mem ht).mono fun y hy => congrArg c (k.left_inv hy).symm
    have he := eq.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
    rw [mfderiv_comp t (h₃.comp _ h₂) h₁, mfderiv_eq_fderiv] at he
    exact DFunLike.congr_fun he v
  have inv (v : B) : D B B k t (D B B c.symm z v) = fderiv ℝ (k ∘ c.symm) z v := by
    have he := mfderiv_comp z h₁ (A.inverse_diff i _ hz)
    rw [mfderiv_eq_fderiv] at he
    exact (DFunLike.congr_fun he v).symm
  ext v
  change D B B c t (Complex.I • D B B c.symm (c (c.symm z)) v) =
    fderiv ℝ (c ∘ k.symm) (k t) (Complex.I • fderiv ℝ (k ∘ c.symm) z v)
  rw [c.right_inv hz, fwd, ← inv]
  exact congrArg (fderiv ℝ (c ∘ k.symm) (k t)) (chartAt_deriv_I s t ht _)

/-- Smoothness of the base complex structure in any real volume chart. -/
theorem chartJ_smooth (hA : A.Regular) (i : Fin A.count)
    (y : B) (hy : y ∈ (A.patch i).chart.target) :
    ContDiffAt ℝ ∞ (fun z => chartJ A i ((A.patch i).chart.symm z)) y := by
  let c := (A.patch i).chart
  let s := c.symm y
  let k := chartAt B s
  have hs : s ∈ k.source := mem_chart_source B s
  have h₁ : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ k s :=
    contMDiffOn_chart.contMDiffAt (k.open_source.mem_nhds hs)
  have h₂ : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ k.symm (k s) :=
    contMDiffOn_chart_symm.contMDiffAt (k.open_target.mem_nhds (k.map_source hs))
  have h₃ : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c (k.symm (k s)) := by
    rw [k.left_inv hs]
    exact (hA.forward i).contMDiffAt (c.open_source.mem_nhds (c.map_target hy))
  have h₄ : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c.symm y :=
    (hA.inverse i).contMDiffAt (c.open_target.mem_nhds hy)
  have a : ContDiffAt ℝ ∞ (c ∘ k.symm) (k s) := (h₃.comp _ h₂).contDiffAt
  have b : ContDiffAt ℝ ∞ (k ∘ c.symm) y := (h₁.comp _ h₄).contDiffAt
  have e := ((a.fderiv_right (m := ∞) (by simp)).comp y b).clm_comp
    ((contDiffAt_const (c := Complex.I • ContinuousLinearMap.id ℝ B)).clm_comp
      (b.fderiv_right (m := ∞) (by simp)))
  apply e.congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds hy,
    (c.continuousAt_symm hy).preimage_mem_nhds (k.open_source.mem_nhds hs)] with z hz ht
  exact chartJ_overlap i s z hz ht

variable {V F X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [TopologicalSpace F] [MeasurableSpace F] [ChartedSpace V F]
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (B × V) X]
    {μ : Measure X} {ν : Measure (B × V)} {δ : Measure F} {dV : Measure V} {n : ℕ}
    {T : VolumeAtlas μ ν} {g : Balanced T n} {C : VolumeAtlas δ dV} {π : X → S}
    {P : FiberBlocks g A C π} {U W : (x : X) → Fin n → TangentSpace 𝓘(ℝ,B × V) x}
    [BorelSpace V] [Measure.IsAddHaarMeasure dV] [Nonempty F]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ B]

/-- The source coefficients alone determine the differentiability order
of the pushforward metric in smooth real volume coordinates. -/
theorem Framed.regular_of_source (f : P.Framed U W)
    (hp : MDifferentiable 𝓘(ℝ,B × V) 𝓘(ℝ,B) π) (O : P.Transitions)
    (hm : 2 < A.dim) (hA : A.Regular) {r : ℕ∞}
    (h : ∀ p j l z, z ∈ (T.patch p).chart.target → ContDiffAt ℝ r (g.D p j l) z)
    (i : Fin A.count) (y : B) (hy : y ∈ (A.patch i).chart.target)
    {u v : B → B} (hu : ContDiffAt ℝ r u y) (hv : ContDiffAt ℝ r v y) :
    ContDiffAt ℝ r ((f.complexProjection hp).volume i) y ∧
      ContDiffAt ℝ r (fun z => (f.complexProjection hp).localMetric i z (u z) (v z)) y :=
  (f.complexProjection hp).regular_of_source O hm h i y hy
    ((chartJ_smooth hA i y hy).of_le (by simp)) hu hv

end NonlinearBKNMorphism.Bochner.FiberBlocks
