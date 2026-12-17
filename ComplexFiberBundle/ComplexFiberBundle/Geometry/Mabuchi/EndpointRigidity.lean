import ComplexFiberBundle.Geometry.Mabuchi.ChordContact
import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeTest
import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeMeasure

noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison
open WeakGeodesic

set_option maxHeartbeats 2400000
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω A B : Forms n Y} {u v : Y → ℝ} [CompactSpace Y]

theorem midpoint_velocities (hu : Endpoint Ω u) (hv : Endpoint Ω v) (y : Y) :
    startSpeed Ω u v y ≤ 2 * (envelope Ω u v (1/2) y - u y) ∧
    2 * (v y - envelope Ω u v (1/2) y) ≤ finishSpeed Ω u v y := by
  have ht : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  obtain ⟨M,_,hm⟩ := endpoint_bound hu hv
  constructor
  · refine le_trans (b := slope (fun t => envelope Ω u v t y) 0 (1/2))
      (csInf_le ⟨-M,?_⟩ ⟨_,ht,rfl⟩) ?_
    · intro b hb
      obtain ⟨t,ht',rfl⟩ := hb
      exact (start_slope hu hv hm y ht').1
    · rw [slope_def_field,envelope_start hu hv]
      exact le_of_eq (by ring)
  · refine le_trans (b := slope (fun t => envelope Ω u v t y) 1 (1/2))
      ?_ (le_csSup ⟨M,?_⟩ ⟨_,ht,rfl⟩)
    · rw [slope_def_field,envelope_finish hu hv]
      exact le_of_eq (by ring)
    · intro b hb
      obtain ⟨t,ht',rfl⟩ := hb
      exact (finish_slope hu hv hm y ht').2

/-- Endpoint estimates for a pair of nearby potentials. The two reference
speeds may satisfy a one-sided inequality instead of an equality. -/
structure Comparison (Ω : Forms n Y) (μ : Measure Y) (u v : Y → ℝ) (ε : ℝ) where
  p : Y → ℝ
  q : Y → ℝ
  hp : Endpoint Ω p
  hq : Endpoint Ω q
  nearLeft : ∀ y, |p y - u y| ≤ ε
  nearRight : ∀ y, |q y - v y| ≤ ε
  ρ : Measure Y
  σ : Measure Y
  first : ℝ
  last : ℝ
  s : ℝ
  hs : 0 < s
  ordered : first ≤ last
  speed : (∫ y, finishSpeed Ω p q y ∂σ) ≤ ∫ y, startSpeed Ω p q y ∂ρ
  leftError : |first + s * ((∫ y, startSpeed Ω p q y ∂μ) -
    (∫ y, startSpeed Ω p q y ∂ρ))| ≤ s * ε
  rightError : |last + s * ((∫ y, finishSpeed Ω p q y ∂μ) -
    (∫ y, finishSpeed Ω p q y ∂σ))| ≤ s * ε

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {μ : Measure Y} [IsFiniteMeasure μ]

def Comparison.bounds (hu : Endpoint Ω u) (hv : Endpoint Ω v) {ε : ℝ}
    (h : Comparison Ω μ u v ε) :
    Bounds μ u v (envelope Ω u v (1/2)) ε where
  left := h.p
  right := h.q
  middle := envelope Ω h.p h.q (1/2)
  v := startSpeed Ω h.p h.q
  w := finishSpeed Ω h.p h.q
  first := h.first
  last := h.last + h.s * ((∫ y, startSpeed Ω h.p h.q y ∂h.ρ) -
    (∫ y, finishSpeed Ω h.p h.q y ∂h.σ))
  slope := ∫ y, startSpeed Ω h.p h.q y ∂h.ρ
  s := h.s
  pos := h.hs
  nearLeft := h.nearLeft
  nearRight := h.nearRight
  nearMid := by
    intro y
    exact (midpoint_contraction h.hp h.hq hu hv h.nearLeft h.nearRight y).trans
      (le_of_eq (by ring))
  initial := fun y => (midpoint_velocities h.hp h.hq y).1
  final := fun y => (midpoint_velocities h.hp h.hq y).2
  vi := start_integrable h.hp h.hq μ
  wi := finish_integrable h.hp h.hq μ
  ordered := h.ordered.trans (le_add_of_nonneg_right
    (mul_nonneg h.hs.le (sub_nonneg.mpr h.speed)))
  leftError := h.leftError
  rightError := by
    apply le_trans _ h.rightError
    apply le_of_eq
    congr 1
    ring

theorem forms_of_comparisons [Measure.IsOpenPosMeasure μ]
    (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (ha : Kahler A) (hb : Kahler B)
    (hA : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      A c z a b = Ω c z a b + ddc u c z a b)
    (hB : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      B c z a b = Ω c z a b + ddc v c z a b)
    (perturb : ∀ ε : ℝ, 0 < ε → Nonempty (Comparison Ω μ u v ε)) : A = B := by
  have ht : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  refine forms_of_contact hu.smooth hv.smooth ha hb hA hB
    (F := envelope Ω u v) (fun _ h y => envelope_le_chord hu hv (Ioo_subset_Icc_self h) y)
    (fun c _ hz _ hf ht' => envelope_test hu hv c ht hz hf ht') ?_
  have h0 : Integrable u μ := by
    simpa only [show envelope Ω u v 0 = u from funext (envelope_start hu hv)] using
      envelope_integrable hu hv (left_mem_Icc.mpr (zero_le_one' ℝ)) μ
  have h1 : Integrable v μ := by
    simpa only [show envelope Ω u v 1 = v from funext (envelope_finish hu hv)] using
      envelope_integrable hu hv (right_mem_Icc.mpr (zero_le_one' ℝ)) μ
  have hi := envelope_integrable hu hv (Ioo_subset_Icc_self ht) μ
  apply Measure.dense_of_ae (μ := μ)
  apply midpoint_ae (a := u) (b := v) (m := envelope Ω u v (1/2))
  · exact (h0.add h1).sub (hi.const_mul 2)
  · intro y
    have h := envelope_le_chord hu hv (Ioo_subset_Icc_self ht) y
    unfold WeakGeodesic.chord at h
    linarith
  · intro ε hε
    exact (perturb ε hε).map (Comparison.bounds hu hv)

end ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison
end
