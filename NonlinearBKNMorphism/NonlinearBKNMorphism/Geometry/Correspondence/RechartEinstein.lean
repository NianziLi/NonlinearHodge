import NonlinearBKNMorphism.Geometry.Correspondence.RechartAction
import NonlinearBKNMorphism.Geometry.Correspondence.EinsteinAction

/-!
# Transporting the Einstein equation through a change of model

The two log determinants agree in matching linear frames and matching
parameter domains. The Levi form transforms under the same linear map.
-/

noncomputable section
namespace NonlinearBKNMorphism.Rechart

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open Graphs.Suspension.PathCover RicciVolume
open Subfibrations Coupling.Global HarmonicMetric.DetMetric
open Filter Set
open scoped Manifold ContDiff Topology

open private coefficientLog coefficientLog_smooth smooth_parameter from
  NonlinearBKNMorphism.Geometry.Correspondence.RicciFrames
open private real_derivative from NonlinearBKNMorphism.Geometry.Correspondence.SuspendedKahler

universe u
attribute [local instance] Graphs.Suspension.PathCover.realModel
  Graphs.Suspension.PathCover.realTower Graphs.Suspension.PathCover.realManifold
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K) {E : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (b : E ≃L[ℂ] L.Y.model) (m : MatrixMetric L)

local notation "L'" => presentation L b
local notation "X'" => ComplexManifold.carrier (space L.Y b)
local notation "V" => L.Y.model
local notation "W" => ComplexManifold.model (ReductiveOfKahlerType.Y (presentation L b))
local notation "J" => 𝓘(ℂ,V)
local notation "Q" => 𝓘(ℂ,W)
private def newModel : W ≃L[ℂ] V := b
local notation "M" => newModel L b

theorem einstein_transported (l : ℝ) (ke : m.EinsteinMetric l) :
    (matrix L b m).EinsteinMetric l := by
  let T := standardFrame (L')
  let C := T.trans (M).toLinearEquiv
  have ke' := (m.einsteinMetric_iff C l).mp ke
  intro φ z hφ hi a w
  let ψ := oldParameter L.Y b φ
  obtain ⟨O,hO,ho,hz⟩ := mem_nhds_iff.mp hφ
  have hf : MDifferentiableOn Q Q φ O := fun _ hx => (hO hx).mdifferentiableWithinAt
  have hz' : M z ∈ (M).symm ⁻¹' O := by
    rwa [mem_preimage,ContinuousLinearEquiv.symm_apply_apply]
  have hψ : ∀ᶠ y in 𝓝 (M z), MDifferentiableAt J J ψ y := by
    have h₀ := ho.preimage (M).symm.continuous
    filter_upwards [h₀.mem_nhds hz'] with y hy using
      (oldParameter_hol L.Y b hf).mdifferentiableAt (h₀.mem_nhds hy)
  have h₁ := smooth_parameter (L') hφ
  have h₂ := smooth_parameter L hψ
  have hd : ∀ᶠ x in 𝓝 z, ∀ u : W,
      D V V ψ (M x) (M u) = M (D W W φ x u) := by
    filter_upwards [hφ,h₁,(M).continuous.continuousAt.eventually hψ,
      (M).continuous.continuousAt.eventually h₂] with x hc hr hc' hr'
    intro u
    exact (real_derivative hc' hr' (M u)).trans ((oldParameter_jac L.Y b hc u).trans
      (congrArg (newModel L b) (real_derivative hc hr u).symm))
  have hj : Function.Injective (D V V ψ (M z)) := by
    intro u v h
    obtain ⟨r,rfl⟩ := (M).surjective u
    obtain ⟨s,rfl⟩ := (M).surjective v
    rw [hd.self_of_nhds,hd.self_of_nhds] at h
    exact congrArg (newModel L b) (hi ((M).injective h))
  have hy (x : W) : ψ (M x) = back L.Y b (φ x) := by
    exact congrArg (fun t => back L.Y b (φ t)) ((M).symm_apply_apply x)
  have he : coefficientLog (L') (matrix L b m).form T φ =ᶠ[𝓝 z]
      coefficientLog L m.form C ψ ∘ newModel L b := by
    filter_upwards [hd] with x hx
    change Real.log (weight (fun u v => m.form.eval (back L.Y b (φ x),
      M (D W W φ x (T u)),M (D W W φ x (T v))))) =
      Real.log (weight (fun u v => m.form.eval (ψ (M x),
        D V V ψ (M x) (M (T u)),D V V ψ (M x) (M (T v)))))
    simp only [hx,hy]
  have hs := coefficientLog_smooth L m.form m.kahler C hψ hj
  have hl := ke' ψ (M z) hψ hj (M a) (M w)
  rw [hd.self_of_nhds,hd.self_of_nhds,hy] at hl
  change -(4 * Real.pi)⁻¹ * levi (coefficientLog (L') (matrix L b m).form T φ)
    z ![a,w] = _
  have hu : fderiv ℝ (newModel L b) z = (M).toContinuousLinearMap.restrictScalars ℝ :=
    ((M).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.fderiv
  have hv : ((M).toContinuousLinearMap.restrictScalars ℝ) ∘ ![a,w] = ![M a,M w] := by
    funext i
    fin_cases i <;> rfl
  rw [levi_congr he,levi_pull hs (M).contDiff.contDiffAt,hu,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,hv]
  exact hl

end NonlinearBKNMorphism.Rechart
