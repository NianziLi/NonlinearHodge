import NonlinearBKNMorphism.Geometry.HarmonicMetrics.EmbeddedCompactRealForm
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticSuspensions

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics
namespace NzLean.NonlinearHarmonicMetrics.Definition520
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
namespace ReductiveGroup.AnalyticPresentation
variable {R : ReductiveGroup} (p : R.AnalyticPresentation)

/-- The original faithful matrices as a holomorphic representation of the
analytic group, using the coordinates of the matrix and of its inverse. -/
def standardRepresentation : p.G.carrier →* Module.End ℂ (Fin R.n → ℂ) :=
  (Units.coeHom _).comp (R.subgroup.subtype.comp p.e.symm.toMonoidHom)

theorem standard_faithful : Function.Injective p.standardRepresentation := by
  intro g h e
  exact p.e.symm.injective (Subtype.ext (Units.ext e))

theorem standard_holomorphic :
    holomorphicRepresentation p.G R.n p.standardRepresentation := by
  intro v i
  let L : R.A →ₗ[ℂ] ℂ :=
    { toFun := fun t => t.1 v i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let C := L.toContinuousLinearMap.comp R.coords.symm.toContinuousLinearMap
  have eq : (fun g => p.standardRepresentation g v i) =
      C ∘ (fun g => R.coord (p.e.symm g)) := by
    funext g
    change (R.rep (p.e.symm g)).1 v i = L (R.coords.symm (R.coord (p.e.symm g)))
    rw [← R.coords_rep, R.coords.symm_apply_apply]
    rfl
  rw [eq]
  exact C.contDiff.contMDiff.comp (p.analytic.of_le le_top)

end ReductiveGroup.AnalyticPresentation

variable {B : KahlerBase.{0}} (X : ReductiveOfKahlerType B) (p : X.G.AnalyticPresentation)

theorem ReductiveOfKahlerType.analyticRealForm
    {ωY : SuspendedMetric.Tensor X.Y} (hY : SuspendedMetric.Kahler X.Y ωY)
    (hK : X.G.CompactRealForm (metricStabilizer X.G X.Y X.action ωY)) :
    let _ := X.analyticAction p
    reductiveWithCompactRealForm p.G (Corollary513.metricStabilizer (X.analyticHolomorphic p)
      hY.realForm) := by
  let _ := X.analyticAction p
  have h := p.compactRealFormVelocity (X.analyticStabilizer p hY) hK
  exact ⟨⟨X.G.n,p.standardRepresentation,p.standard_holomorphic,p.standard_faithful⟩,h⟩

theorem ReductiveOfKahlerType.analyticMetric :
    let _ := X.analyticAction p
    ∃ ωY : X.Y.carrier → SmoothHomotopyPrimitive.Bil X.Y.model,
      ConnectedActionPreservesKahlerClass.IsKahler ωY ∧
      reductiveWithCompactRealForm p.G
        (Corollary513.metricStabilizer (X.analyticHolomorphic p) ωY) := by
  let _ := X.analyticAction p
  obtain ⟨ωY,hY,hK⟩ := X.hasMetric
  exact ⟨hY.realForm,hY.realForm_isKahler,X.analyticRealForm p hY hK⟩

theorem KahlerBase.analyticMetric (B : KahlerBase.{0}) :
    ∃ ωS : B.S.carrier → SmoothHomotopyPrimitive.Bil B.S.model,
      ConnectedActionPreservesKahlerClass.IsKahler ωS := by
  obtain ⟨ωS,hS⟩ := B.kahler
  exact ⟨hS.realForm,hS.realForm_isKahler⟩



/-- Fix one metric on the base before choosing any endpoint. Every matrix
presentation carries a suitable fiber form and compact real form. -/
theorem analyticEndpointMetrics (B : KahlerBase.{0}) :
    ∃ _ωS : {w : B.S.carrier → SmoothHomotopyPrimitive.Bil B.S.model // ConnectedActionPreservesKahlerClass.IsKahler w},
      ∀ (X : ReductiveOfKahlerType B) (p : X.G.AnalyticPresentation),
        ∃ ωY : {w : X.Y.carrier → SmoothHomotopyPrimitive.Bil X.Y.model // ConnectedActionPreservesKahlerClass.IsKahler w},
          let _ := X.analyticAction p
          reductiveWithCompactRealForm p.G
            (Corollary513.metricStabilizer (X.analyticHolomorphic p) ωY.val) := by
  obtain ⟨ωS,hS⟩ := B.analyticMetric
  refine ⟨⟨ωS,hS⟩,fun X p => ?_⟩
  obtain ⟨ωY,hY,hK⟩ := X.analyticMetric p
  exact ⟨⟨ωY,hY⟩,hK⟩

end NzLean.NonlinearHarmonicMetrics.Definition520
end
