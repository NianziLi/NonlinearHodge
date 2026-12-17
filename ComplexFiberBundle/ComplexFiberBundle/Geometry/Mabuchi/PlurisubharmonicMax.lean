import ComplexFiberBundle.Geometry.Mabuchi.RegularizedHessian
import ComplexFiberBundle.Geometry.Mabuchi.PositiveEndpoint

noncomputable section
open Filter Set Topology MeasureTheory
open scoped Manifold ContDiff
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
   [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}


variable {δ : ℝ}

lemma endpoint_strict (hu : Endpoint Ω u) (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom)
    {w : Coord n} (hw : w ≠ 0) :
    0 < Ω c z w (Complex.I • w) + ddc u c z w (Complex.I • w) := by
  obtain ⟨A,hA,he⟩ := hu.positive
  rw [← he c z hz]
  exact ((hA.1 c).2.2 z hz).2.2.1 w hw

/-- Glue a local competitor into a global potential. On the complement of the
closed set the new function agrees locally with the original one. -/
theorem glue_smoothMax (hδ : 0 < δ) (hu : Endpoint Ω u)
    {U K : Set Y} (hU : IsOpen U) (hK : IsClosed K) (hi : K ⊆ U)
    (hc : ContinuousOn v U)
    (hs : ∀ (c : Patch n Y) z, z ∈ c.dom → c.param z ∈ U →
      ContDiffAt ℝ ∞ (v ∘ c.param) z)
    (hp : ∀ (c : Patch n Y) z, z ∈ c.dom → c.param z ∈ U → ∀ w : Coord n, w ≠ 0 →
      0 < Ω c z w (Complex.I • w) + ddc v c z w (Complex.I • w))
    (hg : ∀ y ∈ U, y ∉ K → v y + δ ≤ u y) :
    ∃ f : Y → ℝ, Endpoint Ω f ∧ (∀ y ∈ U, f y = smoothMax δ (u y) (v y)) ∧
      ∀ y ∉ K, f =ᶠ[𝓝 y] u := by
  classical
  let g := fun x => smoothMax δ (u x) (v x)
  let f := U.piecewise g u
  have hin (y) (hy : y ∈ U) : f =ᶠ[𝓝 y] g := by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact piecewise_eq_of_mem _ _ _ hz
  have hout (y) (hy : y ∉ K) : f =ᶠ[𝓝 y] u := by
    filter_upwards [hK.isOpen_compl.mem_nhds hy] with z hz
    by_cases hv : z ∈ U
    · exact (hin z hv).eq_of_nhds.trans (smoothMax_left hδ (hg z hv hz))
    exact piecewise_eq_of_notMem _ _ _ hv
  refine ⟨f,endpoint_of_positive hu.base ⟨?_,?_⟩ ?_,fun y hy => (hin y hy).eq_of_nhds,hout⟩
  · apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y ∈ U
    · have hu' : ContinuousAt u y := hu.smooth.1.continuousAt
      have hv' : ContinuousAt v y := hc.continuousAt (hU.mem_nhds hy)
      have hf' : ContinuousAt (fun t => v t - u t) y := hv'.sub hu'
      have ht : ContinuousAt g y :=
        hu'.add (((chi_smooth δ).continuous.continuousAt (x := v y - u y)).comp
          (f := fun t => v t - u t) (x := y) hf')
      exact ht.congr (hin y hy).symm
    exact hu.smooth.1.continuousAt.congr (hout y (fun hm => hy (hi hm))).symm
  · intro c z hz
    have ht := (c.hol z hz).continuousAt.tendsto
    have hd := (hu.smooth.2 c).contDiffAt (c.openDom.mem_nhds hz)
    apply ContDiffAt.contDiffWithinAt
    by_cases hy : c.param z ∈ U
    · exact (smoothMax_contDiffAt δ hd (hs c z hz hy)).congr_of_eventuallyEq
        ((hin _ hy).comp_tendsto ht)
    exact hd.congr_of_eventuallyEq ((hout _ (fun hm => hy (hi hm))).comp_tendsto ht)
  · intro c z hz w hw
    have ht := (c.hol z hz).continuousAt.tendsto
    have hd := (hu.smooth.2 c).contDiffAt (c.openDom.mem_nhds hz)
    have he {p : Y → ℝ} (h : f =ᶠ[𝓝 (c.param z)] p) :
        ddc f c z w (Complex.I • w) = ddc p c z w (Complex.I • w) := by
      unfold ddc
      have hc' : f ∘ c.param =ᶠ[𝓝 z] p ∘ c.param := h.comp_tendsto ht
      rw [hc'.fderiv.fderiv_eq]
    by_cases hy : c.param z ∈ U
    · rw [he (hin _ hy)]
      exact smoothMax_positive hδ c z w hd (hs c z hz hy) (endpoint_strict hu c hz hw)
        (hp c z hz hy w hw)
    rw [he (hout _ (fun hm => hy (hi hm)))]
    exact endpoint_strict hu c hz hw

theorem Endpoint.smoothMax (hu : Endpoint Ω u) (hv : Endpoint Ω v) (hδ : 0 < δ) :
    Endpoint Ω (fun y => WeakGeodesic.smoothMax δ (u y) (v y)) := by
  obtain ⟨f,hf,he,-⟩ := glue_smoothMax hδ hu isOpen_univ isClosed_univ (Subset.refl univ)
    hv.smooth.1.continuousOn (fun c _ hz _ => (hv.smooth.2 c).contDiffAt (c.openDom.mem_nhds hz))
    (fun c _ hz _ _ hw => endpoint_strict hv c hz hw) (fun _ hy hn => (hn hy).elim)
  rw [show f = _ from funext (fun y => he y (mem_univ _))] at hf
  exact hf

/-- A smooth regularization preserving strict positivity and agreeing
exactly with the winning branch as soon as the gap is at least δ. -/
theorem regularized_max (hu : Endpoint Ω u) (hv : Endpoint Ω v) (hδ : 0 < δ) :
    let f := fun y => smoothMax δ (u y) (v y)
    Endpoint Ω f ∧ ∀ y, max (u y) (v y) ≤ f y ∧
      f y ≤ max (u y) (v y) + δ ∧ f y ≤ max (u y + δ) (v y) ∧
      (v y + δ ≤ u y → f y = u y) ∧ (u y + δ ≤ v y → f y = v y) :=
  ⟨hu.smoothMax hv hδ,fun y => ⟨(smoothMax_bound hδ (u y) (v y)).1,
    (smoothMax_bound hδ _ _).2,smoothMax_le hδ _ _,smoothMax_left hδ,smoothMax_right hδ⟩⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
