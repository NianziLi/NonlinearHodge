import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardVertical
import NonlinearBKNMorphism.Geometry.Subfibrations.BranchedKahler

/-!
# The Chern form of the ambient line along one fiber

A log squared norm of a nonzero holomorphic function accounts for the
change of frame. Its Levi form vanishes. The remaining term is the
sum of the theta and Fubini–Study potentials in unitary coordinates.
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

open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open private chart_formula from NonlinearBKNMorphism.Geometry.HarmonicMetric.PolarizedWeights
open private levi_multiple from NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernPower

theorem chart_curvature (L : Line.Atlas M B.atlas.Projective)
    (s : S) (b : Bool) (z : Z) (r : Z → ℂ)
    (hr : ContDiffAt ℂ ∞ r z) (hne : r z ≠ 0)
    (h : ∀ᶠ t in 𝓝 z, L.logWeight (B.fiberPlot s b z) (B.fiberPlot s b t) =
      -2 * Real.pi * FlatFS.linePotential t - Real.log (‖r t‖ ^ 2)) (v w : Z) :
    val L.c₁ (B.fiberPlot s b z)
      ![D Z M (B.fiberPlot s b) z v,D Z M (B.fiberPlot s b) z w] =
    FlatFS.metric 1 Real.pi⁻¹ z v w := by
  let a := -2 * Real.pi
  have hp := FlatFS.linePotential_smooth.contDiffAt (x := z)
  have he : levi (L.logWeight (B.fiberPlot s b z) ∘ B.fiberPlot s b) z =
      levi (a • FlatFS.linePotential) z := by
    rw [← one_smul ℝ (levi (a • FlatFS.linePotential) z)]
    apply levi_root hr hne (hp.const_smul a)
    exact h.mono fun t ht => by rw [one_mul]; exact ht
  rw [chart_formula L (B.fiberPlot_hol s b z), he, levi_multiple hp a,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul,levi_apply hp,← FlatFS.linePotential_curv,curv_apply]
  unfold a
  field_simp
  ring

def SplitCurvature (L : Line.Atlas M B.atlas.Projective) (s : S) : Prop :=
  ∀ (b : Bool) (z v w : Z),
    val L.c₁ (B.fiberPlot s b z)
      ![D Z M (B.fiberPlot s b) z v,D Z M (B.fiberPlot s b) z w] =
    FlatFS.metric 1 Real.pi⁻¹ z v w

theorem vertical_positive {L : Line.Atlas M B.atlas.Projective} {s : S}
    (h : B.SplitCurvature L s) (x : B.atlas.Projective) (hx : B.atlas.base x = s)
    (v : M) (hv : D M ℂ B.atlas.base x v = 0) (hn : v ≠ 0) :
    0 < val L.c₁ x ![v,Complex.I • v] := by
  have hx' : x ∈ range (B.insert s) := by rw [(B.range_insert s).2]; exact hx
  obtain ⟨y,rfl⟩ := hx'
  obtain ⟨b,_,z,_,rfl⟩ := Twisted.patch_surjective _ y
  have hk : v ∈ LinearMap.ker (D M ℂ B.atlas.base (B.fiberPlot s b z)).toLinearMap := hv
  rw [← B.fiberPlot_exact] at hk
  obtain ⟨w,hw⟩ := hk
  have he : D Z M (B.fiberPlot s b) z w = v := hw
  have hnw : w ≠ 0 := by rintro rfl; exact hn (he.symm.trans (map_zero _))
  have hc := B.fiberPlot_hol s b
  have hj : D Z M (B.fiberPlot s b) z (Complex.I • w) =
      Complex.I • D Z M (B.fiberPlot s b) z w :=
    pseudoHolomorphic_of_smooth hc (fun t => smoothAt_of_complex (hc t)) z w
  change 0 < val L.c₁ (B.fiberPlot s b z) ![v,Complex.I • v]
  rw [← he,← hj,h]
  exact FlatFS.positive zero_lt_one (inv_pos.mpr Real.pi_pos) _ _ hnw

end NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
