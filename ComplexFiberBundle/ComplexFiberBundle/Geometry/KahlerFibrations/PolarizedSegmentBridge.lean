import ComplexFiberBundle.Geometry.KahlerFibrations.ChernRepresented
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedCorrespondence
import ComplexFiberBundle.Geometry.Mabuchi.MabuchiTotalScalar
import ComplexFiberBundle.Geometry.Mabuchi.TransitiveFromSegments

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open ComplexFiberBundle.Geometry.ChernConnections.Assoc423 (realManifold)
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieAlgebras
open ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

universe u v

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  [CompactSpace Y] [T2Space Y]
  {ι : Type u} {L : LineAtlas n Y ι} {Ω : Forms n Y}
  {G S X : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
  {f : X.carrier → S.carrier} {U : FrameAtlas (evalGroup (polarizedGroup L)) f}

local notation "Z" => Coord n

open ComplexFiberBundle.Geometry.Mabuchi
open OrbitMinimum EndpointComparison

/-- Global segment estimates yield the entire orbit statement, even when
the scalar constant of the second metric is initially unspecified. -/
theorem transitive_of_segment_test [ConnectedSpace Y]
    (A : PolarizedAction L (complexFrame G))
    (ho : Kahler Ω) (hL : InChernClass L Ω)
    {c : ℝ} (hc : ∀ b : Patch n Y, ∀ x ∈ b.dom, CscK.scalar (Ω b) x = c)
    (hseg : ∀ P Q p q, RepresentsForm Ω P p → RepresentsForm Ω Q q →
      SegmentTest Ω P Q p q c) : CscKTransitive A Ω := by
  obtain ⟨v,hv⟩ := (represents_iff_chern ho hL).mpr ⟨ho,hL⟩
  intro η he hη hs
  obtain ⟨d,hd⟩ := hs
  obtain ⟨w,hw⟩ := (represents_iff_chern ho hL).mpr ⟨he,hη⟩
  have h : c = d := KEnergy.same_scalar ho ho he hv.1 hw.1 hv.2.2 hw.2.2 hc hd
  exact polarized_transitive_of_segments A ho hL hw hc (h.symm ▸ hd) hseg

/-- Construct the full Lie group in its natural topology, then use a
single model metric in both associated-bundle directions. -/
theorem polarized_from_segment_test [ConnectedSpace Y]
    (ho : Kahler Ω) (hL : InChernClass L Ω)
    {c : ℝ} (hc : ∀ b : Patch n Y, ∀ x ∈ b.dom, CscK.scalar (Ω b) x = c)
    (hseg : ∀ P Q p q, RepresentsForm Ω P p → RepresentsForm Ω Q q →
      SegmentTest Ω P Q p q c) :
    letI := actionTopology (evalGroup (polarizedGroup L))
    ∃ (G : ComplexManifold.{0}) (_ : Group G.carrier)
      (_ : LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier)
      (A : PolarizedAction L (complexFrame G))
      (e : G.carrier ≃* polarizedGroup L),
        IsHomeomorph e ∧ (∀ g, A.act g = (e g).val) ∧
        CscKTransitive A Ω ∧ PolarizedCorrespondence.{u,v} A Ω c := by
  let : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  let := actionTopology (evalGroup (polarizedGroup L))
  obtain ⟨G,r,l,A,e,he,hg⟩ := polarizedGroupPresentation L
  have ht := transitive_of_segment_test A ho hL hc hseg
  exact ⟨G,r,l,A,e,he,hg,ht,polarizedCorrespondence A ho hL hc ht⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
