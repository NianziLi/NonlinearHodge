import ComplexFiberBundle.Cohomology.Sheaves.FiberTangentSheaf
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # The complex manifold structure of the sliced fiber -/

noncomputable section
open TopologicalSpace Filter
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
open CoverDolbeault

universe u
variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V) (s : S)

private theorem fiber_inverse_val (i : ι) (a : Fiber f s) (h : s ∈ (k.base i).source)
    {z : V} (hz : z ∈ k.fiberTarget s i) :
    ((k.fiberChart s i a h).symm z).val = (k.chart i).symm (k.base i s, z) := by
  classical
  change (if ht : z ∈ k.fiberTarget s i then
    (⟨(k.chart i).symm (k.base i s, z), k.inverseChart_lands_in_fiber s i h ht⟩ : Fiber f s)
    else a).val = _
  erw [dite_eq_left hz]

private theorem sliceChange_coincides (i j : ι) (a b : Fiber f s)
    (hi : s ∈ (k.base i).source) (hj : s ∈ (k.base j).source) {z : V}
    (hz : z ∈ k.fiberTarget s i) :
    (k.fiberChart s j b hj) ((k.fiberChart s i a hi).symm z) =
      (k.chart j ((k.chart i).symm (k.base i s, z))).2 :=
  congrArg (fun y => (k.chart j y).2) (k.fiber_inverse_val s i a hi hz)

/-- Restrict smooth ambient chart transitions to the fixed-base slice.
All charts of the sliced atlas are compatible, at the same order. -/
theorem fiber_isManifold {n : WithTop ℕ∞}
    (h : ∀ i j (z : B × V), z ∈ (k.chart i).target →
      (k.chart i).symm z ∈ (k.chart j).source →
      ContDiffAt ℂ n (fun p => k.chart j ((k.chart i).symm p)) z) :
    letI := k.fiberChartedSpace s
    IsManifold 𝓘(ℂ,V) n (Fiber f s) := by
  letI := k.fiberChartedSpace s
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨i, a, hi, rfl⟩ := he
  obtain ⟨j, b, hj, rfl⟩ := he'
  let c := k.fiberChart s i a hi
  let d := k.fiberChart s j b hj
  have sm : ContDiffOn ℂ n (fun z => d (c.symm z)) (c.symm.trans d).source := by
    intro z hz
    have hzi : z ∈ k.fiberTarget s i := hz.1
    have hzj : (k.chart i).symm (k.base i s, z) ∈ (k.chart j).source := by
      rw [k.source j, ← k.fiber_inverse_val s i a hi hzi]
      exact hz.2
    have hdiff := h i j (k.base i s, z) hzi hzj
    have slice : ContDiffAt ℂ n (fun t : V => (k.base i s, t)) z :=
      contDiffAt_const.prodMk contDiffAt_id
    have hmap := (hdiff.comp z slice).snd
    apply hmap.contDiffWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact k.sliceChange_coincides s i j a b hi hj ht.1
    · exact k.sliceChange_coincides s i j a b hi hj hzi
  simpa [c, d, Function.comp_def, OpenPartialHomeomorph.trans_apply] using sm

/-- Smooth adapted total charts and their inverses give the fiber a
complex manifold structure in all dimensions. -/
theorem fiber_isManifold_of_smoothCharts {n : WithTop ℕ∞}
    (hchart : ∀ i, ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,B × V) n (k.chart i) (k.chart i).source)
    (hinv : ∀ i, ContMDiffOn 𝓘(ℂ,B × V) 𝓘(ℂ,E) n (k.chart i).symm (k.chart i).target) :
    letI := k.fiberChartedSpace s
    IsManifold 𝓘(ℂ,V) n (Fiber f s) := by
  apply k.fiber_isManifold
  intro i j z hi hj
  have g := (hchart j _ hj).contMDiffAt ((k.chart j).open_source.mem_nhds hj)
  have f := (hinv i z hi).contMDiffAt ((k.chart i).open_target.mem_nhds hi)
  exact contMDiffAt_iff_contDiffAt.mp (g.comp z f)

/-- For any fiber dimension the slice transitions have complex Fréchet
derivatives, from the original atlas and holomorphy of its inverse charts. -/
theorem sliceChange_differentiableAt (hinv : k.InverseHolomorphic) (i j : ι)
    (a b : Fiber f s) (hi : s ∈ (k.base i).source) (hj : s ∈ (k.base j).source)
    {z : V} (hz : z ∈ ((k.fiberChart s i a hi).symm.trans (k.fiberChart s j b hj)).source) :
    DifferentiableAt ℂ (fun t => k.fiberChart s j b hj ((k.fiberChart s i a hi).symm t)) z := by
  let p := (k.base i s, z)
  have ht : p ∈ (k.chart i).target := hz.1
  let y := (k.chart i).symm p
  have hiy : y ∈ (U.U i : Set X) := by
    rw [← k.source i]
    exact (k.chart i).map_target ht
  have hjy : y ∈ U.U j := by
    change (k.chart i).symm (k.base i s, z) ∈ U.U j
    rw [← k.fiber_inverse_val s i a hi hz.1]
    exact hz.2
  have hchart := ((k.total_derivative j ⟨y,hjy⟩).mdifferentiableAt).snd
  have hI := hinv i ⟨y,hiy⟩
  change MDifferentiableAt _ _ _ (k.chart i ((k.chart i).symm p)) at hI
  rw [(k.chart i).right_inv ht] at hI
  have hcoord := mdifferentiableAt_iff_differentiableAt.mp (hchart.comp p hI)
  have hslice := (hasFDerivAt_prodMk_right (𝕜 := ℂ) (k.base i s) z).differentiableAt
  apply (hcoord.comp z hslice).congr_of_eventuallyEq
  filter_upwards [(k.open_fiberTarget s i).mem_nhds (show z ∈ k.fiberTarget s i from hz.1)] with t ht
  exact k.sliceChange_coincides s i j a b hi hj ht

section Curve

variable {X S E B ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} (s : S)
/-- In complex dimension one the Cauchy integral theorem upgrades the
holomorphic chart transitions to analytic ones, without any higher-order
ambient atlas assumption. -/
theorem curveFiber_isManifold (A : Atlas (E := E) (B := B) f U ℂ) (hinv : InverseHolomorphic (X := X) (S := S) (E := E) (B := B) (V := ℂ) A)
    (n : WithTop ℕ∞) : letI := A.fiberChartedSpace s
                       IsManifold 𝓘(ℂ,ℂ) n (Fiber f s) := by
  letI := A.fiberChartedSpace s
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨i, a, hi, rfl⟩ := he
  obtain ⟨j, b, hj, rfl⟩ := he'
  let c := A.fiberChart s i a hi
  let d := A.fiberChart s j b hj
  have hD : DifferentiableOn ℂ (fun z => d (c.symm z)) (c.symm.trans d).source :=
    fun z hz => (A.sliceChange_differentiableAt s hinv i j a b hi hj hz).differentiableWithinAt
  have sm := hD.contDiffOn (n := n) (c.symm.trans d).open_source
  simpa [c, d, Function.comp_def, OpenPartialHomeomorph.trans_apply] using sm

end Curve
end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus
open CoverDolbeault

universe u
variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  {k : Atlas (E := E) (B := B) f U V} (C : Calculus k)
variable (s : S) (a b : Atlas.Fiber f s)

/-- The arbitrary value used to extend the inverse chart outside its
target does not affect the intrinsic Kodaira–Spencer map. -/
theorem intrinsicKodairaSpencerAt_anchor_independent (v : TangentSpace 𝓘(ℂ,B) s) :
    C.intrinsicKodairaSpencerAt s a v = C.intrinsicKodairaSpencerAt s b v := rfl

end NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus
