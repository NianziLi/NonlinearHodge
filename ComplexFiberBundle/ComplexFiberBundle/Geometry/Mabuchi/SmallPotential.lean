import ComplexFiberBundle.Geometry.Mabuchi.PositiveEndpoint
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKCompactPositivity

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

open ComplexFiberBundle.Geometry.KahlerFibrations.CscK (eventually_positive)
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open Metric

variable {χ : Y → ℝ}

private lemma scaled_smooth (hχ : SmoothPotential (n := n) χ) (t : ℝ) :
    SmoothPotential (n := n) (fun y => t * χ y) :=
  ⟨continuous_const.mul hχ.1, fun c => contDiffOn_const.mul (hχ.2 c)⟩

lemma scaled_ddc (hχ : SmoothPotential (n := n) χ) (t : ℝ)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) (a b : Coord n) :
    ddc (fun y => t * χ y) c z a b = t * ddc χ c z a b := by
  have hs := (hχ.2 c).contDiffAt (c.openDom.mem_nhds hz)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (χ ∘ c.param)) z := hs.fderiv_right (by simp)
  have h : fderiv ℝ (fderiv ℝ ((fun y => t * χ y) ∘ c.param)) z =
      t • fderiv ℝ (fderiv ℝ (χ ∘ c.param)) z := by
    apply HasFDerivAt.fderiv
    refine ((hd.differentiableAt (by simp)).hasFDerivAt.const_smul t).congr_of_eventuallyEq ?_
    filter_upwards [c.openDom.mem_nhds hz] with w hw
    exact ((((hχ.2 c).contDiffAt (c.openDom.mem_nhds hw)).differentiableAt
      (by simp)).hasFDerivAt.const_smul t).fderiv
  simp only [ddc,h,smul_apply,smul_eq_mul]
  ring

private def blendPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) (t : ℝ) (b : E) : E := a + t • b

private lemma blendPoint_continuous {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : X} {s : X → ℝ} {f g : X → E}
    (hf : ContinuousAt f x) (hs : ContinuousAt s x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => blendPoint (f y) (s y) (g y)) x := hf.add (hs.smul hg)

private lemma blend_eval (A B : Bilinear n) (t : ℝ) (a b : Coord n) :
    blendPoint A t B a b = A a b + t * B a b := rfl

variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y]

/-- A fixed smooth direction is admissible on a two-sided interval
independent of the point and the chart. -/
theorem small_potential (hΩ : Kahler Ω) (hχ : SmoothPotential (n := n) χ) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r → ∃ T : Forms n Y, Kahler T ∧
      ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, T c z a b = Ω c z a b + t * ddc χ c z a b := by
  let P := fun t (y : Y) => ∀ (c : Patch n Y) z, z ∈ c.dom → c.param z = y →
    ∀ a : Coord n, a ≠ 0 → 0 < Ω c z a (Complex.I • a) +
      ddc (fun x => t * χ x) c z a (Complex.I • a)
  have hh : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ (univ : Set Y), P t y := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    obtain ⟨d,-,hy⟩ := smoothPatchCover (n := n) y
    obtain ⟨hz,-,hr⟩ := readSpec d hy
    have hread : ContinuousAt (fun q : ℝ × Y => reader d q.2) (0,y) :=
      hr.continuousAt.comp (f := Prod.snd) (x := ((0 : ℝ),y)) continuousAt_snd
    let B := fun q : ℝ × Y => blendPoint (Ω d (reader d q.2))
      (q.1 / 2) (delta (χ ∘ d.param) (reader d q.2))
    have hc : ContinuousAt B (0,y) := by
      have h₁ : ContinuousAt (fun q : ℝ × Y => Ω d (reader d q.2)) (0,y) :=
        ((hΩ.1 d).1.continuousOn.continuousAt (d.openDom.mem_nhds hz)).comp
          (f := fun q : ℝ × Y => reader d q.2) (x := (0,y)) hread
      have h₂ : ContinuousAt (fun q : ℝ × Y => delta (χ ∘ d.param) (reader d q.2)) (0,y) :=
        (delta_smooth_at ((hχ.2 d).contDiffAt
          (d.openDom.mem_nhds hz))).continuousAt.comp
            (f := fun q : ℝ × Y => reader d q.2) (x := (0,y)) hread
      have h₃ : ContinuousAt (fun q : ℝ × Y => q.1 / 2) (0,y) :=
        continuousAt_fst.div_const 2
      exact blendPoint_continuous h₁ h₃ h₂
    have h₀ : B (0,y) = Ω d (reader d y) := by
      apply ContinuousLinearMap.ext
      intro a
      apply ContinuousLinearMap.ext
      intro b
      dsimp only [B]
      rw [blend_eval,zero_div,zero_mul,add_zero]
    have hbase : ∀ a : Coord n, a ≠ 0 → 0 < B (0,y) a (Complex.I • a) := by
      rw [h₀]
      exact ((hΩ.1 d).2.2 _ hz).2.2.1
    filter_upwards [hc.eventually (eventually_positive hbase),
      continuousAt_snd.eventually (d.openImage.eventually_mem hy)] with q hq hy'
    intro c x hx he
    have hq' := readSpec d hy'
    refine positive_on_patch hΩ (scaled_smooth hχ q.1) c d hx hq'.1
      (he.trans hq'.2.1.symm) ?_
    intro a ha
    rw [scaled_ddc hχ q.1 d hq'.1]
    refine (hq a ha).trans_eq ?_
    dsimp only [B]
    rw [blend_eval,delta_apply,ddc]
    ring
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hh
  refine ⟨r,hr,?_⟩
  intro t ht
  have h := hr' (show t ∈ closedBall (0 : ℝ) r by
    rwa [mem_closedBall,Real.dist_eq,sub_zero])
  obtain ⟨T,hT,he⟩ := (endpoint_of_positive hΩ (scaled_smooth hχ t)
    (fun c z hz => h (c.param z) (mem_univ _) c z hz rfl)).positive
  refine ⟨T,hT,?_⟩
  intro c z hz a b
  rw [he c z hz,scaled_ddc hχ t c hz]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
