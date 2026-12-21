import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardWeight
import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardExtension
import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardPositiveBase
import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardSplitClass
import NonlinearBKNMorphism.Geometry.HarmonicMetric.CompactPositiveGluing

/-!
# Chern representatives of the relative polarization

Each prescribed fiber can be given its cscK form by the Chern curvature
of a smooth metric on the global line. Patching gives a single metric
positive in every vertical direction.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
open Set Filter Topology Manifold
open scoped Manifold ContDiff Classical
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open Coupling.Global Subfibrations Bochner Bochner.Line.Atlas
local notation "J" => 𝓘(ℂ,ℂ)
local notation "M" => ((ℂ × ℂ) × ℂ)
local notation "K" => 𝓘(ℂ,M)
local notation "Z" => Coord 2
local notation "J₂" => 𝓘(ℂ,Coord 2)
local notation "R" => 𝓘(ℝ,M)
local notation "R₂" => 𝓘(ℝ,Coord 2)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
    [IsManifold 𝓘(ℂ,ℂ) ∞ S] (B : Branch S)

open HarmonicMetric.CompactPositive
variable [CompactSpace S]

local notation "L" => B.atlas.metricAtlas

/-- The metric on the ambient line can be chosen separately for each s. -/
theorem adjust (s : S) :
    ∃ (u : B.atlas.Projective → ℝ) (hu : ContMDiff R 𝓘(ℝ,ℝ) ∞ u),
      B.SplitCurvature (scale L u hu) s := by
  obtain ⟨φ,hφ,he⟩ := B.weight_correction s
  obtain ⟨f,hf,hg⟩ := B.extend_insert s φ hφ
  let a : ℝ := -2 * Real.pi
  have ha : a ≠ 0 := mul_ne_zero (by norm_num) Real.pi_pos.ne'
  let u := fun x => f x / a
  have hu : ContMDiff R 𝓘(ℝ,ℝ) ∞ u := hf.div_const a
  refine ⟨u,hu,?_⟩
  intro b z v w
  let p := B.fiberPlot s b
  let c := Twisted.chart (B.twist s) b (z 0)
  let t := Twisted.param (B.twist s) b
  let i := B.atlas.lineCore.indexAt (p z)
  let q := (b,z 0)
  let r := B.frameRatio s i q
  have hz : z ∈ c.target := Twisted.mem_target _ _ _
  have ht : t z ∈ (Twisted.polarization (B.twist s)).U q := c.map_target hz
  have hi : B.insert s (t z) ∈ B.atlas.lineDomain i := (L).center (p z)
  have hr : r (t z) ≠ 0 ∧ ContMDiffAt J₂ J ∞ r (t z) := B.frameRatio_hol s hi ht
  have hd : ContDiffAt ℂ ∞ (r ∘ t) z :=
    contMDiffAt_iff_contDiffAt.mp (hr.2.comp z (Twisted.param_smooth _ _ z))
  apply B.chart_curvature _ _ _ _ (r ∘ t) hd hr.1
  have hn := (B.fiberPlot_hol s b z).continuousAt.eventually
    (((L).opened (p z)).eventually_mem ((L).center (p z)))
  filter_upwards [hn,c.open_target.eventually_mem hz] with y hy hy'
  have hq : t y ∈ (Twisted.polarization (B.twist s)).U q := c.map_target hy'
  have h := he (p z) q (t y) hy hq
  have hyt : Twisted.localFrame (B.twist s) q (t y) = y := c.right_inv hy'
  rw [hyt] at h
  change Real.log ((L).h (p z) (p y) * Real.exp (a * (f (p y) / a))) = _
  rw [Real.log_mul ((L).pos _ _ hy).ne' (Real.exp_pos _).ne',Real.log_exp,mul_div_cancel₀ _ ha]
  have ef : f (p y) = φ (t y) := congrFun hg (t y)
  rw [ef]
  exact h

theorem positive_metric [SecondCountableTopology S] :
    ∃ (u : B.atlas.Projective → ℝ) (hu : ContMDiff R 𝓘(ℝ,ℝ) ∞ u),
      B.RelPositive (scale L u hu) := by
  apply glue B.atlas.base (B.atlas.base_hol.mdifferentiable (by simp)) L
  intro s
  obtain ⟨u,hu,h⟩ := B.adjust s
  exact ⟨u,hu,B.vertical_positive h⟩

end NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
