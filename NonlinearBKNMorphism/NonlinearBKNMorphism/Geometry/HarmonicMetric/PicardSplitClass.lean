import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardLevi

/-!
# Restriction of a Chern form as a cscK metric

The restriction is computed in every holomorphic parameter of the
ruling, so that the scalar curvature statement is independent of the
choice of the two affine charts.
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

theorem split_inClass {L : Line.Atlas M B.atlas.Projective} {s : S}
    (h : B.SplitCurvature L s) :
    Twisted.inClass (B.twist s) (B.restrictForm L.c₁ s) := by
  let u := B.twist s
  obtain ⟨om,hK,hL,hlocal,hscalar⟩ := Twisted.polarized_product u
  suffices he : B.restrictForm L.c₁ s = om by
    rw [he]
    exact ⟨hK,hL,4*Real.pi,hscalar⟩
  funext d x
  by_cases hx : x ∈ d.dom
  · obtain ⟨b,a,t,ht,hy⟩ := Twisted.patch_surjective u (d.param x)
    obtain ⟨g,_,hg⟩ := PatchPullback.change_at hx ht hy.symm
    have eq : B.insert s ∘ d.param =ᶠ[𝓝 x] B.fiberPlot s b ∘ g :=
      hg.near.mono fun _ hz => congrArg (B.insert s) hz
    have hm := eq.mfderiv_eq (I := R₂) (I' := R)
    rw [mfderiv_comp x
      ((smoothAt_of_complex (B.fiberPlot_hol s b (g x))).mdifferentiableAt (by simp))
      (mdifferentiableAt_iff_differentiableAt.mpr (hg.diff.restrictScalars ℝ)),
      mfderiv_eq_fderiv] at hm
    have hv (v : Z) : D Z M (B.insert s ∘ d.param) x v =
        D Z M (B.fiberPlot s b) (g x) (fderiv ℝ g x v) := DFunLike.congr_fun hm v
    have he : B.insert s (d.param x) = B.fiberPlot s b (g x) := eq.self_of_nhds
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [B.restrictForm_apply _ _ _ _ hx,he,hv,hv,
      hK.2 d (Twisted.patch u b a) x g hx hg.target hg.diff hg.near v w,
      hlocal b a _ hg.target]
    exact h b (g x) _ _
  · rw [(hK.1 d).2.1 x hx]
    simp [restrictForm,readFiber,hx]

end NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
