import ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPolarizationOrbit

noncomputable section
open Filter Set Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u v
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
    {ι : Type u} {L : LineAtlas n Y ι} {Ω η : Forms n Y} {U : TopologicalSpace.Opens Y}

open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Algebra.LieGroups
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

variable [CompactSpace Y] [T2Space Y]

/-- In any Lie presentation of the full polarized group with its compact-open
topology, the identity component is transitive on the polarized cscK forms. -/
theorem transitive_of_presentation
    {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
    (A : PolarizedAction L (complexFrame G)) (e : G.carrier ≃* polarizedGroup L)
    (hh : letI := actionTopology (evalGroup (polarizedGroup L)); IsHomeomorph e)
    (ha : ∀ g, A.act g = (e g).val)
    (ho : Kahler Ω) (hL : InChernClass L Ω)
    {c : ℝ} (hc : ∀ b : Patch n Y, ∀ x ∈ b.dom, CscK.scalar (Ω b) x = c) :
    CscKTransitive A Ω := by
  let := actionTopology (evalGroup (polarizedGroup L))
  let : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  intro η he hη hd
  obtain ⟨g,hg,h⟩ := Component.polarized_orbit ho hL hc he hη hd
  have hcont : Continuous e.symm := e.toEquiv.continuous_symm_iff.mpr hh.isOpenMap
  have hm : e.symm g ∈ connectedComponent (1 : G.carrier) := by
    have h' := hcont.mapsTo_connectedComponent 1 hg
    rwa [map_one] at h'
  refine ⟨⟨e.symm g,hm⟩,?_⟩
  change pull (A.act (e.symm g)) Ω = η
  rwa [ha,e.apply_symm_apply]

/-- Example 4.28. For a polarized compact complex manifold carrying the
prescribed cscK metric, the full liftable automorphism group has a reductive
Lie presentation. The maximal compact stabilizer acts Hamiltonianly. The
associated construction and its converse use the same model metric, also
when the fiber, automorphism group or base is disconnected. -/
theorem polarized_full
    (ho : Kahler Ω) (hL : InChernClass L Ω)
    {c : ℝ} (hc : ∀ b : Patch n Y, ∀ x ∈ b.dom, CscK.scalar (Ω b) x = c) :
    letI := actionTopology (evalGroup (polarizedGroup L))
    ∃ (G : ComplexManifold.{0}) (_ : Group G.carrier)
      (_ : LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier)
      (A : PolarizedAction L (complexFrame G))
      (e : G.carrier ≃* polarizedGroup L),
        IsHomeomorph e ∧ (∀ g, A.act g = (e g).val) ∧
        CscKTransitive A Ω ∧ PolarizedCorrespondence.{u,v} A Ω c := by
  let : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  let := actionTopology (evalGroup (polarizedGroup L))
  obtain ⟨G,r,l,A,e,hh,ha⟩ := polarizedGroupPresentation L
  have ht := transitive_of_presentation A e hh ha ho hL hc
  exact ⟨G,r,l,A,e,hh,ha,ht,polarizedCorrespondence A ho hL hc ht⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
