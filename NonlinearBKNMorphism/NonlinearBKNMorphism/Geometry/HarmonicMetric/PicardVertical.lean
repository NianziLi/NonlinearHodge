import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardContinuous
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledProjectiveTangent
import NonlinearBKNMorphism.Geometry.Correspondence.ChernGerm
import NonlinearBKNMorphism.Geometry.HarmonicMetric.PolarizedWeights
import NonlinearBKNMorphism.Geometry.Subfibrations.ImmersedKahler

/-!
# All vertical directions of the compact Picard family

The homogeneous presentation identifies an open set of the unitary
ruling with an open set of the actual fiber. We use a local left inverse
and the splitting of the projection to check exactness over the reals.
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

def fiberPlot (s : S) (b : Bool) : Z → B.atlas.Projective :=
  B.insert s ∘ Twisted.param (B.twist s) b

theorem fiberPlot_hol (s : S) (b : Bool) :
    ContMDiff J₂ K ∞ (B.fiberPlot s b) :=
  (B.fiber_hol (B.index s) s (B.in_chart s) (B.twist s) rfl).comp
    (Twisted.param_smooth (B.twist s) b)

omit [IsManifold J ∞ S] in
theorem fiberPlot_base (s : S) (b : Bool) (z : Z) :
    B.atlas.base (B.fiberPlot s b z) = s :=
  (show B.fiberPlot s b z ∈ {x | (B.atlas.proj x).1 = s} from by
    rw [← (B.range_insert s).2]
    exact ⟨_,rfl⟩)

theorem fiberPlot_injective (s : S) (b : Bool) (z : Z) :
    Function.Injective (D Z M (B.fiberPlot s b) z) := by
  let u := B.twist s
  let y := Twisted.param u b z
  obtain ⟨g,hg,he⟩ := B.fiber_leftInverse (B.index s) s (B.in_chart s) u rfl y
  let c := Twisted.chart u b (z 0)
  have hc : z ∈ c.target := Twisted.mem_target u b z
  have hd : ContMDiffAt K J₂ ∞ (c ∘ g) (B.fiberPlot s b z) := by
    have ht : g (B.fiberPlot s b z) = y := he.self_of_nhds
    exact (Twisted.chart_smooth u b (z 0) (show g (B.fiberPlot s b z) ∈ c.source
      from ht.symm ▸ c.map_target hc)).comp _ hg
  have hr : (c ∘ g) ∘ B.fiberPlot s b =ᶠ[𝓝 z] id := by
    filter_upwards [c.open_target.eventually_mem hc,
      (Twisted.param_smooth u b z).continuousAt.eventually he] with t ht h
    exact (congrArg c h).trans (c.right_inv ht)
  have hm := hr.mfderiv_eq (I := R₂) (I' := R₂)
  rw [mfderiv_comp z ((smoothAt_of_complex hd).mdifferentiableAt (by simp))
    ((smoothAt_of_complex (B.fiberPlot_hol s b z)).mdifferentiableAt (by simp)),mfderiv_id] at hm
  intro v w hv
  exact ((DFunLike.congr_fun hm v).symm.trans
    (congrArg (mfderiv R R₂ (c ∘ g) (B.fiberPlot s b z)) hv)).trans
      (DFunLike.congr_fun hm w)

theorem base_onto (x : B.atlas.Projective) :
    Function.Surjective (D M ℂ B.atlas.base x) := by
  obtain ⟨g,hg,hs,he⟩ := B.atlas.base_section x
  have hm := mfderiv_comp (B.atlas.base x)
    ((smoothAt_of_complex (B.atlas.base_hol _)).mdifferentiableAt (by simp))
    ((smoothAt_of_complex hs).mdifferentiableAt (by simp))
  rw [he,mfderiv_id] at hm
  have ht : Function.Surjective (D M ℂ B.atlas.base (g (B.atlas.base x))) :=
    fun v => ⟨D ℂ M g (B.atlas.base x) v,DFunLike.congr_fun hm.symm v⟩
  rwa [hg] at ht

theorem fiberPlot_exact (s : S) (b : Bool) (z : Z) :
    LinearMap.range (D Z M (B.fiberPlot s b) z).toLinearMap =
    LinearMap.ker (D M ℂ B.atlas.base (B.fiberPlot s b z)).toLinearMap := by
  let A := (D Z M (B.fiberPlot s b) z).toLinearMap
  let L := (D M ℂ B.atlas.base (B.fiberPlot s b z)).toLinearMap
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,rfl⟩
    have hm := mfderiv_comp z
      ((smoothAt_of_complex (B.atlas.base_hol (B.fiberPlot s b z))).mdifferentiableAt (by simp))
      ((smoothAt_of_complex (B.fiberPlot_hol s b z)).mdifferentiableAt (by simp))
    rw [show B.atlas.base ∘ B.fiberPlot s b = fun _ => s from funext (B.fiberPlot_base s b),
      mfderiv_const] at hm
    exact DFunLike.congr_fun hm.symm v
  · have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective L from B.base_onto _),
      finrank_top] at h
    rw [LinearMap.finrank_range_of_inj (show Function.Injective A from B.fiberPlot_injective _ _ _)]
    have hz : Module.finrank ℝ Z = 4 := by
      rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex]
      simp [Coord]
    simp only [Module.finrank_prod,Complex.finrank_real_complex] at h
    rw [hz]
    change Module.finrank ℝ (LinearMap.ker L) ≤ 4
    omega

end NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
