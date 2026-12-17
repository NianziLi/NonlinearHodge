import ComplexFiberBundle.Geometry.HodgeVariation.FlatGermMonodromy
import ComplexFiberBundle.Geometry.PeriodMaps.SmoothCurveAtlas
import ComplexFiberBundle.Geometry.FlatBundles.UniversalCoverFromPaths
import ComplexFiberBundle.Topology.Coverings.CoverDeckGroup
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section

open Set Filter
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.Common

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open DifferentialModuli

variable {X : Type} {S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    {f : X → S} (A : SmoothProjectiveCurves f)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g) (s : S)

theorem curveAnalytic :
    let _ := curveCharts A genus s
    IsManifold 𝓘(ℂ, ℂ) ⊤ (CurveFiber f s) := by
  letI := curveCharts A genus s
  let j := atlas (curveCoordinates A) (fiber_nonempty genus) s
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨k,rfl⟩ z hz
  let e := (j.e i).symm.trans (j.e k)
  have hd : DifferentiableOn ℂ e e.source := by
    intro w hw
    have h := j.compatible i k ((j.e i).symm w) ((j.e i).map_target hw.1) hw.2
    rw [(j.e i).right_inv hw.1] at h
    exact h.differentiableWithinAt
  have hc : ContDiffAt ℂ ⊤ e z := (hd.analyticAt (e.open_source.mem_nhds hz.1)).contDiffAt
  exact hc.contDiffWithinAt

/-- The heat source has the very same charts, points and topology as the
fiber used for the monodromy representation. -/
abbrev curveManifold : ComplexManifold.{0} :=
  letI := curveCharts A genus s
  letI : CompactSpace (CurveFiber f s) := FiberChart.compact (A.localChart s)
  letI : T2Space (CurveFiber f s) := FiberChart.hausdorff (A.localChart s)
  { carrier := CurveFiber f s
    model := ℂ
    charted := curveCharts A genus s
    smoothAtlas := curveAnalytic A genus s
    countableBasis := ChartedSpace.secondCountable_of_sigmaCompact ℂ (CurveFiber f s) }

theorem curveCompact : CompactSpace (curveManifold A genus s).carrier :=
  FiberChart.compact (A.localChart s)

theorem curveConnected : ConnectedSpace (curveManifold A genus s).carrier :=
  (genus s).choose_spec.2.1

include A genus in
/-- The path-class cover with the fundamental group acting by inverse
displacement. The last equivalence fixes the convention on every based
loop, so the equivariance can be used with the actual monodromy. -/
theorem curveDeck (o : CurveFiber f s) :
    ∃ (D : Type) (_ : TopologicalSpace D) (_ : SimplyConnectedSpace D)
      (_ : MulAction (FundamentalGroup (CurveFiber f s) o) D)
      (_ : ContinuousConstSMul (FundamentalGroup (CurveFiber f s) o) D)
      (π : D → CurveFiber f s),
      (IsCoveringMap π ∧ Function.Surjective π) ∧
      ((∀ (γ : FundamentalGroup (CurveFiber f s) o) (d : D), π (γ • d) = π d) ∧
        (∀ a b : D, π b = π a →
          ∃! γ : FundamentalGroup (CurveFiber f s) o, γ • a = b)) ∧
      ∃ d₀ : D, π d₀ = o ∧ ∀ (c : Path o o) (d : D),
        (∃ l : Path d₀ d, ∀ t, π (l t) = c t) ↔
          d = (FundamentalGroup.fromPath (X := CurveFiber f s) (x := o) ⟦c⟧)⁻¹ • d₀ := by
  letI := curveCharts A genus s
  letI : ConnectedSpace (CurveFiber f s) := curveConnected A genus s
  letI : LocallyPathConnectedSpace (CurveFiber f s) :=
    ChartedSpace.locallyPathConnectedSpace ℂ _
  letI : PathConnectedSpace (CurveFiber f s) := .of_locallyPathConnectedSpace
  obtain ⟨P⟩ := exists_cover_of_complex_manifold (curveManifold A genus s)
    (ComplexFiberBundle.Geometry.FlatBundles.PathCover.universal _)
  let π := P.projection
  have hp : IsCoveringMap π := P.covering
  have hs := surjective_of_pointedCover hp
  let b : (x : CurveFiber f s) → CoverFiber π x := fun x => ⟨(hs x).choose,(hs x).choose_spec⟩
  have free (x : CurveFiber f s) (g : deckGroup π) (hg : g • (b x).val = (b x).val) :
      g = 1 := deckGroup_free hp _ _ _ (hg.trans (one_smul _ _).symm)
  have tr (x : CurveFiber f s) (y : CoverFiber π x) :
      ∃ g : deckGroup π, g • (b x).val = y.val :=
    deckGroup_transitive hp _ _ ((b x).property.trans y.property.symm)
  let e := deckGroupEquiv hp (deckGroup_preserves π) b free tr o
  let act : MulAction (FundamentalGroup (CurveFiber f s) o) P.total :=
    MulAction.compHom P.total e.toMonoidHom
  let cont : ContinuousConstSMul (FundamentalGroup (CurveFiber f s) o) P.total :=
    ⟨fun γ => (e γ).property.1⟩
  refine ⟨P.total,P.topology,P.simplyConnected,act,cont,π,⟨hp,hs⟩,
    ⟨fun γ => deckGroup_preserves π (e γ),?_⟩,(b o).val,(b o).property,?_⟩
  · intro x y h
    obtain ⟨g,hg⟩ := deckGroup_transitive hp x y h.symm
    have he : e (e.symm g) • x = y := by rw [e.apply_symm_apply,hg]
    exact ⟨e.symm g,he,fun γ hγ => e.injective (deckGroup_free hp x _ _ (hγ.trans he.symm))⟩
  · intro c d
    let γ := FundamentalGroup.fromPath (X := CurveFiber f s) (x := o) ⟦c⟧
    have he : e γ = (displacement hp b tr c)⁻¹ := rfl
    have h : γ⁻¹ • (b o).val = (coverEndpoint hp c (b o)).val := by
      change e (γ⁻¹) • (b o).val = _
      rw [map_inv,he,inv_inv]
      exact displacement_spec hp b tr c
    rw [h]
    exact ⟨fun ⟨l,hl⟩ => (coverEndpoint_of_lift hp c (b o) l hl).symm,
      fun hd => hd.symm ▸ ⟨coverLift hp c (b o),projects_coverLift hp c (b o)⟩⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.Common
end
