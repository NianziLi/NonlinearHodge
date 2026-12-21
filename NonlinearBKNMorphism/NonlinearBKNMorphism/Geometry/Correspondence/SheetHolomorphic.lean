import NonlinearBKNMorphism.Geometry.Correspondence.PathHorizontalHol
import NonlinearBKNMorphism.Geometry.Correspondence.PathDifferential

/-!
# Holomorphic sheet coordinates on translated axes

On every open set where a continuous branch projects to the identity,
its germ in the path cover charts is the identity. This applies to the
whole sheet used by the suspension atlas.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u
attribute [local instance] realModel realTower realManifold

variable {K : KahlerBase.{u}}
local notation "B" => K.S.model

theorem sheet_section (p : PathCover K) {s : K.S.carrier} (hs : s ∈ (atlas K).sheet p) :
    endpoint ∘ (atlas K).branch p =ᶠ[𝓝 s] id := by
  filter_upwards [((atlas K).sheet_open p).eventually_mem hs] with t ht
  exact (atlas K).sheet_proj ht

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 K.S.model]

theorem sheet_smooth (p : PathCover K) {s : K.S.carrier} (hs : s ∈ (atlas K).sheet p) :
    ContMDiffAt 𝓘(𝕜,B) 𝓘(𝕜,B) ∞ ((atlas K).branch p) s :=
  contMDiffAt_iff.mpr ⟨(atlas K).sheet_continuous hs,
    (contDiffAt_id.congr_of_eventuallyEq (section_germ (sheet_section p hs))).contDiffWithinAt⟩

theorem sheet_derivative (p : PathCover K) {s : K.S.carrier} (hs : s ∈ (atlas K).sheet p) :
    HasMFDerivAt 𝓘(𝕜,B) 𝓘(𝕜,B) ((atlas K).branch p) s (ContinuousLinearMap.id 𝕜 B) :=
  ⟨(atlas K).sheet_continuous hs, ((hasFDerivAt_id (𝕜 := 𝕜) _).congr_of_eventuallyEq
    (section_germ (sheet_section p hs))).hasFDerivWithinAt⟩

namespace Axes

variable (L : ReductiveOfKahlerType K)
local notation "V" => L.Y.model
local notation "X" => CoverAtlas.Space (atlas K) L

theorem slicePath_regular [IsManifold 𝓘(𝕜,B) ∞ K.S.carrier]
    (x : X) {s : B} (hs : (s,(0 : V)) ∈ domain L x) :
    ContMDiffAt 𝓘(𝕜,B) 𝓘(𝕜,B) ∞ (slicePath L x) s := by
  have hc : ContMDiffAt 𝓘(𝕜,B) 𝓘(𝕜,B) ∞ (baseChart L x).symm (origin L x + s) :=
    contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _)) hs.1.1
  have ha : ContMDiffAt 𝓘(𝕜,B) 𝓘(𝕜,B) ∞ (fun t : B => origin L x + t) s :=
    (contDiff_const.add contDiff_id).contMDiff.contMDiffAt
  exact (sheet_smooth 𝕜 (path L x) hs.1.2).comp s (hc.comp s ha)

theorem slicePath_holomorphic (x : X) {s : B} (hs : (s,(0 : V)) ∈ domain L x) :
    MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) (slicePath L x) s :=
  (slicePath_regular ℂ L x hs).mdifferentiableAt (by simp)

theorem slicePath_smooth (x : X) {s : B} (hs : (s,(0 : V)) ∈ domain L x) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (slicePath L x) s :=
  slicePath_regular ℝ L x hs

end Axes
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
