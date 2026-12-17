import ComplexFiberBundle.Geometry.KahlerFibrations.PrincipalAxes
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction

variable {S G P : ComplexManifold.{0}} [Group G.carrier]
  {J K D R : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [CompactSpace J] [ChartedSpace K J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace R] [ChartedSpace D R]

/-- A convergent base ultrafilter can be read in a single local frame.
The compact structure group supplies the missing limit in that frame. -/
theorem compactPrincipalProper (π : PrincipalAtlas ℝ S.model K D S.carrier J R) :
    IsProperMap π.proj := by
  refine isProperMap_iff_ultrafilter.mpr ⟨π.regularProj.continuous,?_⟩
  intro F s hF
  obtain ⟨U,σ,τ,ho,hs,hσ,hτ⟩ := π.frames s
  let k := (F.map τ).lim
  have hk : Tendsto τ F (𝓝 k) := (F.map τ).le_nhds_lim
  have hu : Tendsto (σ ∘ π.proj) F (𝓝 (σ s)) :=
    (hσ s hs).2.1.continuousAt.tendsto.comp hF
  have ha := (π.regularAct.continuous.tendsto (σ s,k)).comp (hu.prodMk_nhds hk)
  refine ⟨π.act (σ s,k),(π.over _ _).trans (hσ s hs).1,?_⟩
  have ht : Tendsto id F (𝓝 (π.act (σ s,k))) := by
    apply ha.congr'
    filter_upwards [hF.eventually (ho.mem_nhds hs)] with r hr
    exact (hτ r hr).1
  simpa only [Tendsto,Filter.map_id] using ht

/-- The smooth stabilizer reduction in Example 4.28 is a closed embedding
in addition to satisfying the immersion condition. Compactness and the
equivariance over the original base suffice. -/
theorem closedReductionEmbedding
    {π : PrincipalAtlas ℂ S.model G.model P.model S.carrier G.carrier P.carrier}
    (i : WeakReduction (S := S) (H := G) (P := P) π J K D R)
    (hi : Function.Injective i.hom) :
    IsProperMap i.bundle.proj ∧ IsProperMap i.inc ∧ IsClosedEmbedding i.inc := by
  have hp := compactPrincipalProper (S := S) i.bundle
  have hi' : Function.Injective i.inc := by
    intro r t h
    have hb : i.bundle.proj r = i.bundle.proj t := by rw [← i.over,← i.over,h]
    obtain ⟨k,hk,_⟩ := i.bundle.torsor r t hb
    have he : i.hom k = 1 := by
      have ha : π.act (i.inc r,i.hom k) = i.inc r := by
        rw [← i.intertwines,hk,h]
      exact (π.torsor (i.inc r) (i.inc r) rfl).unique ha (π.rightOne _)
    have hk' : k = 1 := hi (he.trans (map_one i.hom).symm)
    rw [hk',i.bundle.rightOne] at hk
    exact hk
  have hproper := isProperMap_of_comp_of_t2 i.smooth.continuous π.regularProj.continuous
    (by rw [show π.proj ∘ i.inc = i.bundle.proj from funext i.over]; exact hp)
  exact ⟨hp,hproper,IsClosedEmbedding.of_continuous_injective_isClosedMap
    i.smooth.continuous hi' hproper.isClosedMap⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
