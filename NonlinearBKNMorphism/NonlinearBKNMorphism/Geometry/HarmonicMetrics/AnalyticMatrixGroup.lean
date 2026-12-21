import NonlinearBKNMorphism.Geometry.HarmonicMetrics.TranslatedComplexAtlas

noncomputable section

open Set Filter Topology TopologicalSpace ChartedSpace
open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.HarmonicMetrics.MatrixAtlas
open scoped Manifold ContDiff

namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup


private lemma groupTopology {L A : Type*} [Group L] [TopologicalSpace L]
    [NormedRing A] [NormedAlgebra ℂ A] (i : L →* A) (hi : IsEmbedding i)
    (j : A →L[ℂ] A) (hj : ∀ g, j (i g) = i (g⁻¹)) : IsTopologicalGroup L where
  continuous_mul := by
    apply hi.continuous_iff.mpr
    simp only [Function.comp_def,map_mul]
    exact (hi.continuous.comp continuous_fst).mul (hi.continuous.comp continuous_snd)
  continuous_inv := by
    apply hi.continuous_iff.mpr
    change Continuous (fun x => i (x⁻¹))
    rw [show (fun x => i (x⁻¹)) = j ∘ i from funext fun x => (hj x).symm]
    exact j.continuous.comp hi.continuous

variable (R : ReductiveGroup)

/-- The complex Lie group that realizes a closed linear presentation.
The matrix entries and inverse entries give an embedding, and each
translated chart is obtained by a fixed complex-linear projection. -/
structure AnalyticPresentation where
  G : ComplexManifold.{0}
  [group : Group G.carrier]
  [topGroup : IsTopologicalGroup G.carrier]
  [lie : LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
  e : R.Points ≃* G.carrier
  embedding : IsEmbedding (fun g => R.coord (e.symm g))
  analytic : ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,Slot R.n → ℂ) ⊤
    (fun g => R.coord (e.symm g))
  P : (Slot R.n → ℂ) →L[ℂ] G.model
  chart : ∀ g y : G.carrier,
    chartAt G.model g y = P (R.coord (e.symm (g⁻¹ * y)) - R.coord 1)

instance {R : ReductiveGroup} (p : R.AnalyticPresentation) : Group p.G.carrier := p.group
instance {R : ReductiveGroup} (p : R.AnalyticPresentation) :
    IsTopologicalGroup p.G.carrier := p.topGroup
instance {R : ReductiveGroup} (p : R.AnalyticPresentation) :
    LieGroup 𝓘(ℂ,p.G.model) ⊤ p.G.carrier := p.lie

theorem AnalyticPresentation.connected {R : ReductiveGroup} (p : R.AnalyticPresentation)
    (hc : IsConnected (range R.coord)) : ConnectedSpace p.G.carrier := by
  apply p.embedding.toHomeomorph.connectedSpace_iff.mpr
  apply isConnected_iff_connectedSpace.mp
  rwa [show range (fun g => R.coord (p.e.symm g)) = range R.coord from
    p.e.symm.surjective.range_comp R.coord]

/-- The analytic group structure is constructed from the zero locus,
with no smoothness or rank condition on a chosen list of equations. -/
theorem analyticPresentation : Nonempty R.AnalyticPresentation := by
  let _ : TopologicalSpace R.Points := TopologicalSpace.induced (rep R) inferInstance
  have hi : IsEmbedding (rep R) := (rep_injective R).isEmbedding_induced
  have hc : IsEmbedding R.coord := by
    rw [show R.coord = coords R ∘ rep R from funext fun x => (coords_rep R x).symm]
    exact (coords R).toHomeomorph.isEmbedding.comp hi
  let _ : T2Space R.Points := hc.t2Space
  let _ : SecondCountableTopology R.Points := hc.secondCountableTopology
  obtain ⟨j,hj⟩ := rep_inversion R
  let _ : IsTopologicalGroup R.Points := groupTopology (rep R) hi j hj
  obtain ⟨h,P,h₁,h₀,_,hP,hs⟩ := identityChart (rep R) hi (fun a ha => rep_closed R a ha)
  obtain ⟨c,hl,ha,_,he⟩ := translatedComplexAtlas h (rep R) j hj h₁ h₀ P hP hs
  let _ : ChartedSpace (matrixTangent (rep R)) R.Points := c
  let _ : LieGroup 𝓘(ℂ,matrixTangent (rep R)) ⊤ R.Points := hl
  let G : ComplexManifold.{0} := {carrier := R.Points, model := matrixTangent (rep R)}
  let Q := P.comp (coords R).symm.toContinuousLinearMap
  refine ⟨{ G := G
            group := inferInstanceAs (Group R.Points)
            topGroup := inferInstanceAs (IsTopologicalGroup R.Points)
            lie := hl
            e := MulEquiv.refl R.Points
            embedding := hc
            analytic := ?_
            P := Q
            chart := ?_ }⟩
  · change ContMDiff 𝓘(ℂ,matrixTangent (rep R)) 𝓘(ℂ,Slot R.n → ℂ) ⊤ R.coord
    rw [show R.coord = coords R ∘ rep R from funext fun x => (coords_rep R x).symm]
    exact (coords R).contDiff.contMDiff.comp ha
  · intro g y
    change chartAt (matrixTangent (rep R)) g y =
      Q (R.coord (g⁻¹ * y) - R.coord 1)
    rw [he,← coords_rep,← coords_rep,← map_sub]
    simp [Q]

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
end
