import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardWeightRatio
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledMetric
import NonlinearBKNMorphism.Cohomology.Sections.ChernChart

/-!
# A smooth correction to the ambient weight on each ruled fiber

A local metric weight is the squared norm of the frame. Since
`frameRatio` converts unitary coordinates into ambient coordinates,
the corresponding unitary frame has squared norm equal to the ambient
weight times the squared norm of the ratio. Subtracting its logarithm
from the reference log weight gives a global function on the fiber.
-/

noncomputable section
open Filter Topology Set
open scoped Manifold ContDiff
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback (Coord)
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle (height)
open Subfibrations (smoothAt_of_complex)
local notation "J" => 𝓘(ℂ,ℂ)
local notation "R" => 𝓘(ℝ,ℝ)
local notation "J₂" => 𝓘(ℂ,Coord 2)
local notation "R₂" => 𝓘(ℝ,Coord 2)
local notation "M" => ((ℂ × ℂ) × ℂ)

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

private theorem weight_identity {r r' g t : ℂ} {h h' P P' : ℝ}
    (hr : r ≠ 0) (hr' : r' ≠ 0) (hg : g ≠ 0) (ht : t ≠ 0) (hh : 0 < h)
    (he : r * t = g * r') (hw : h' = h * ‖g‖ ^ 2) (hP : P = P' + height t) :
    -2 * Real.pi * P - Real.log (‖r‖ ^ 2) - Real.log h =
      -2 * Real.pi * P' - Real.log (‖r'‖ ^ 2) - Real.log h' := by
  have hl := congrArg (fun a : ℂ => Real.log ‖a‖) he
  rw [norm_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hr) (norm_ne_zero_iff.mpr ht),
    Real.log_mul (norm_ne_zero_iff.mpr hg) (norm_ne_zero_iff.mpr hr')] at hl
  have hv : Real.pi * P = Real.pi * P' + Real.log ‖t‖ := by
    rw [hP,height,mul_add,mul_div_cancel₀ _ Real.pi_ne_zero]
  rw [hw,Real.log_mul hh.ne' (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)),Real.log_pow,
    Real.log_pow,Real.log_pow]
  push_cast
  linear_combination -2 * hv - 2 * hl

private theorem weight_adjust_smooth {a : Coord 2} {r : ℂ} {h : ℝ} (hr : r ≠ 0) (hh : 0 < h) :
    ContDiffAt ℝ ∞ (fun t : Coord 2 × ℂ × ℝ =>
      -2 * Real.pi * FlatFS.linePotential t.1 - Real.log (‖t.2.1‖ ^ 2) - Real.log t.2.2)
        (a,r,h) :=
  ((contDiffAt_const.mul (FlatFS.linePotential_smooth.contDiffAt.comp _ contDiffAt_fst)).sub
    ((contDiffAt_snd.fst.norm_sq ℂ).log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hr)))).sub
      (contDiffAt_snd.snd.log hh.ne')

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
  [IsManifold J ∞ S] [CompactSpace S] (B : Branch S) (s : S)

local notation "uₛ" => B.twist s

private def adjustment (p : Atlas.LineIndex S) (q : Bool × ℂ) (x : Twisted uₛ) : ℝ :=
  -2 * Real.pi * FlatFS.linePotential (Twisted.localFrame uₛ q x) -
    Real.log (‖B.frameRatio s p q x‖ ^ 2) - Real.log (B.atlas.lineMetric p (B.insert s x))

private theorem adjustment_eq {p p' : Atlas.LineIndex S} {q q' : Bool × ℂ} {x : Twisted uₛ}
    (hp : B.insert s x ∈ B.atlas.lineDomain p) (hp' : B.insert s x ∈ B.atlas.lineDomain p')
    (hq : x ∈ (Twisted.polarization uₛ).U q) (hq' : x ∈ (Twisted.polarization uₛ).U q') :
    B.adjustment s p q x = B.adjustment s p' q' x :=
  weight_identity (B.frameRatio_hol s hp hq).1 (B.frameRatio_hol s hp' hq').1
    (B.atlas.lineFactor_ne p' p hp' hp) ((Twisted.polarization uₛ).nonzero q' q x hq' hq)
    (B.atlas.lineMetric_pos p hp) (B.frameRatio_change s hp' hp hq' hq)
    (B.atlas.lineMetric_change p p' hp hp') (Twisted.weight_change uₛ q' q x hq' hq)

private theorem adjustment_smooth {p : Atlas.LineIndex S} {q : Bool × ℂ} {x : Twisted uₛ}
    (hp : B.insert s x ∈ B.atlas.lineDomain p) (hq : x ∈ (Twisted.polarization uₛ).U q) :
    ContMDiffAt R₂ R ∞ (B.adjustment s p q) x := by
  have hι : ContMDiffAt R₂ 𝓘(ℝ,M) ∞ (B.insert s) x :=
    smoothAt_of_complex (B.fiber_hol _ _ (B.in_chart s) _ rfl x)
  have hF : ContMDiffAt R₂ R₂ ∞ (Twisted.localFrame uₛ q) x :=
    smoothAt_of_complex (Twisted.chart_smooth uₛ q.1 q.2 hq)
  obtain ⟨hr,hr'⟩ := B.frameRatio_hol s hp hq
  have hR := smoothAt_of_complex hr'
  have hH := (B.atlas.lineMetric_smooth p hp).comp x hι
  let f := fun z => (Twisted.localFrame uₛ q z,B.frameRatio s p q z,B.atlas.lineMetric p (B.insert s z))
  have hf : ContMDiffAt R₂ 𝓘(ℝ,Coord 2 × ℂ × ℝ) ∞ f x :=
    hF.prodMk_space (hR.prodMk_space hH)
  have h := (weight_adjust_smooth (a := Twisted.localFrame uₛ q x) hr
    (B.atlas.lineMetric_pos p hp)).contMDiffAt
  have hc := h.comp (f := f) x hf
  exact hc

/-- The corrected metric is the unitary reference metric, in every pair
of overlapping line frames on the fiber. No smooth dependence on `s` is used. -/
theorem weight_correction_all :
    ∃ φ : Twisted uₛ → ℝ, ContMDiff R₂ R ∞ φ ∧
      ∀ (p : Atlas.LineIndex S) (q : Bool × ℂ) (x : Twisted uₛ),
        B.insert s x ∈ B.atlas.lineDomain p → x ∈ (Twisted.polarization uₛ).U q →
          Real.log (B.atlas.lineMetric p (B.insert s x)) + φ x =
            -2 * Real.pi * FlatFS.linePotential (Twisted.localFrame uₛ q x) -
              Real.log (‖B.frameRatio s p q x‖ ^ 2) := by
  choose p hp using fun x => B.atlas.lineDomain_cover (B.insert s x)
  choose q hq using (Twisted.polarization uₛ).cover
  let φ : Twisted uₛ → ℝ := fun x => B.adjustment s (p x) (q x) x
  have he (x : Twisted uₛ) (i : Atlas.LineIndex S) (j : Bool × ℂ)
      (hi : B.insert s x ∈ B.atlas.lineDomain i) (hj : x ∈ (Twisted.polarization uₛ).U j) :
      φ x = B.adjustment s i j x :=
    B.adjustment_eq s (hp x) hi (hq x) hj
  refine ⟨φ,?_,?_⟩
  · intro x
    have hι : ContinuousAt (B.insert s) x :=
      (B.fiber_hol _ _ (B.in_chart s) _ rfl x).continuousAt
    apply (B.adjustment_smooth s (hp x) (hq x)).congr_of_eventuallyEq
    filter_upwards [hι.eventually ((B.atlas.lineDomain_open _).eventually_mem (hp x)),
      ((Twisted.polarization uₛ).isOpen _).eventually_mem (hq x)] with y hi hj
    exact he y _ _ hi hj
  · intro i j x hi hj
    rw [he x i j hi hj, adjustment, add_sub_cancel]

/-- Formulation in the Bochner line atlas of the ambient bundle. -/
theorem weight_correction :
    ∃ φ : Twisted uₛ → ℝ, ContMDiff R₂ R ∞ φ ∧
      ∀ (y : B.atlas.Projective) (q : Bool × ℂ) (x : Twisted uₛ),
        B.insert s x ∈ B.atlas.metricAtlas.U y → x ∈ (Twisted.polarization uₛ).U q →
          B.atlas.metricAtlas.logWeight y (B.insert s x) + φ x =
            -2 * Real.pi * FlatFS.linePotential (Twisted.localFrame uₛ q x) -
              Real.log (‖B.frameRatio s (B.atlas.lineCore.indexAt y) q x‖ ^ 2) := by
  obtain ⟨φ,hφ,he⟩ := B.weight_correction_all s
  exact ⟨φ,hφ,fun y => he (B.atlas.lineCore.indexAt y)⟩

end NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
