import ComplexFiberBundle.Geometry.KahlerFibrations.TransitiveStabilizer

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

/-- Both associated-bundle directions use the same full group, the same
metric on the model fiber and hence the same compact stabilizer. The
geometric data include the equivariant Hamiltonians on the entire subgroup. -/
structure PolarizedCorrespondence (A : PolarizedAction L (complexFrame G))
    (Ω : Forms n Y) (c : ℝ) : Prop where
  reductive : IsReductiveComplexGroup G
  maximal : IsMaximalCompact (polarizedStabilizer A Ω)
  geometry : PolarizedGeometry A Ω
  components : ∀ g : G.carrier, ∃ k : polarizedStabilizer A Ω,
    g ∈ connectedComponent (k : G.carrier)
  forward :
    letI : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
    let K := polarizedStabilizer A Ω
    letI : SecondCountableTopology K :=
      (show SecondCountableTopology ↥(K : Set G.carrier) from inferInstance)
    ∀ (S P : ComplexManifold.{0})
      (π : PrincipalAtlas ℂ S.model G.model P.model S.carrier G.carrier P.carrier)
      (V D R : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [ChartedSpace V K] [LieGroup 𝓘(ℝ,V) ∞ K]
      [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
      [TopologicalSpace R] [ChartedSpace D R] [IsManifold 𝓘(ℝ,D) ∞ R]
      (i : WeakReduction (S := S) (H := G) (P := P) π K V D R),
      i.hom = K.subtype → AssociatedCscK A i Ω c
  converse : ∀ {S X : ComplexManifold.{0}} {κ : Type v} {H : TotalLineAtlas X κ}
      {f : X.carrier → S.carrier} {D : SmoothProducts H L f} (m : D.Metric),
    SmoothProducts.CoupledTo A m Ω c

/-- The full group need not be connected. Once the identity component
is transitive on the polarized cscK locus, its compact form gives maximal
compactness for the full stabilizer, and every base component admits the
same isometric reference. -/
theorem polarizedCorrespondence (A : PolarizedAction L (complexFrame G))
    (ho : Kahler Ω) (hL : InChernClass L Ω)
    {c : ℝ} (hc : ∀ b : Patch n Y, ∀ x ∈ b.dom, CscK.scalar (Ω b) x = c)
    (ht : CscKTransitive A Ω) : PolarizedCorrespondence.{u,v} A Ω c := by
  let : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  have hm := ht.meets ho hL ⟨c,hc⟩
  obtain ⟨hr,hk,_⟩ := polarizedIdentityRealForm A ho hL ⟨c,hc⟩
  obtain ⟨hT,hf,hG⟩ := polarizedGroupReductivity A ho hL ⟨c,hc⟩
  have hg : PolarizedGeometry A Ω :=
    ⟨hr,hk,hT,hf,fun _ => hG hm,fullStabilizerHamiltonian A ho hL ⟨c,hc⟩⟩
  refine ⟨(hG hm).1,(hG hm).2,hg,hm,?_,?_⟩
  · let K := polarizedStabilizer A Ω
    let : SecondCountableTopology K :=
      (show SecondCountableTopology ↥(K : Set G.carrier) from inferInstance)
    dsimp only
    intro S P π V D R _ _ _ _ _ _ _ _ _ _ _ i hi
    apply associatedCscK A ho hL hc i (hi.symm ▸ K.subtype_injective)
    intro g
    rw [hi]
    exact ⟨fun h => ⟨⟨g,h⟩,rfl⟩,by rintro ⟨k,rfl⟩; exact k.property⟩
  · intro S X κ H f D m
    exact SmoothProducts.coupledTo_of_transitive ht ho hL hc m

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
