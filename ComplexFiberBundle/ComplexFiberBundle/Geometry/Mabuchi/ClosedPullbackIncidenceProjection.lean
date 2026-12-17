import ComplexFiberBundle.Geometry.Mabuchi.ProperKahlerPullback
import ComplexFiberBundle.Geometry.Mabuchi.KahlerCompactClosedTest

/-!
Li–Sheng, arXiv 2602.13838v3, §5, proof of Lemma 5.26 near line 2205.
For the closedness step in the orbit parametrization, restrict the pullback
pairs to a compact set of forms and a fixed target form. Restricting the
first coordinate to the closed subset F and projecting onto the second
coordinate gives precisely the required compact intersection.
-/

noncomputable section

open Set
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff

namespace ComplexFiberBundle.Geometry.Mabuchi

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u

/-- The forms whose pullback by some member of a closed subset of G
is the fixed form w constitute a closed subset of the Kähler space. -/
theorem isClosed_pullbackIncidenceProjection (Y : ComplexManifold.{u})
    [CompactSpace Y.carrier] (G : Subgroup (Diffeos Y))
    (hsub : (G : Set (Diffeos Y)) ⊆ autZero Y)
    (hclosed : letI : TopologicalSpace (Diffeos Y) :=
                 ClosedAutomorphismSubgroupInDiff.smoothTopology Y
               IsClosed ((Subtype.val : ↥(autZero Y) → Diffeos Y) ⁻¹'
                 (G : Set (Diffeos Y)))) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    letI : TopologicalSpace (Diffeos Y) := ClosedAutomorphismSubgroupInDiff.smoothTopology Y
    ∀ (w0 : Y.carrier → Bil Y.model), IsKahler w0 →
      letI : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
      ∀ (w : ↥(H0 w0)) (F : Set ↥G), IsClosed F →
        IsClosed {η : ↥(H0 w0) | ∃ g : ↥G, g ∈ F ∧
          pullTwo η.val g.val.val = w.val} := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  letI : TopologicalSpace (Diffeos Y) := ClosedAutomorphismSubgroupInDiff.smoothTopology Y
  letI : IsScalarTower ℝ ℂ Y.model := by
    constructor
    intro a b v
    rw [Algebra.smul_def a b]
    exact mul_smul (algebraMap ℝ ℂ a) b v
  letI : IsManifold 𝓘(ℂ,Y.model) ⊤ Y.carrier := Y.smoothAtlas
  refine fun w0 hw0 => ?_
  letI : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
  refine fun w F hF => ?_
  let S : Set ↥(H0 w0) :=
    {η | ∃ g : ↥G, g ∈ F ∧ pullTwo η.val g.val.val = w.val}
  change IsClosed S
  refine Iff.mpr (kahler_isClosed_iff_compact_inter w0 hw0 S) ?_
  intro D hD
  let C : Set (↥(H0 w0) × ↥(H0 w0)) := D ×ˢ {w}
  have hC : IsCompact C := hD.prod isCompact_singleton
  let P : Set (↥G × ↥(H0 w0)) :=
    {p | ∃ k : ↥(H0 w0), (p.2, k) ∈ C ∧
      k.val = pullTwo p.2.val p.1.val.val}
  have hP : IsCompact P :=
    ProperKahlerPullback.isCompact_pullbackPairs Y G hsub hclosed w0 hw0 C hC
  have hF' : IsClosed ((Prod.fst : ↥G × ↥(H0 w0) → ↥G) ⁻¹' F) :=
    hF.preimage continuous_fst
  have he : Prod.snd '' (P ∩ (Prod.fst ⁻¹' F)) = S ∩ D := by
    ext η
    constructor
    · rintro ⟨⟨g, ξ⟩, ⟨hp, hg⟩, rfl⟩
      obtain ⟨k, ⟨hξ, hk⟩, hpull⟩ := hp
      have hkw : k = w := hk
      subst k
      exact ⟨⟨g, hg, hpull.symm⟩, hξ⟩
    · rintro ⟨⟨g, hg, hpull⟩, hη⟩
      refine ⟨(g, η), ⟨?_, hg⟩, rfl⟩
      exact ⟨w, ⟨hη, rfl⟩, hpull.symm⟩
  rw [← he]
  exact (hP.inter_right hF').image continuous_snd

end ComplexFiberBundle.Geometry.Mabuchi

end
