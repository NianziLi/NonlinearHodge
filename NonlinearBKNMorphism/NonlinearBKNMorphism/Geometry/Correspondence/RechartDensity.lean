import NonlinearBKNMorphism.Geometry.Correspondence.FanoEuclidean
import NonlinearBKNMorphism.Geometry.Correspondence.PositiveDensity

/-! # Anticanonical densities under a change of coordinate model -/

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
private def densityModel : W ≃L[ℂ] V := b
local notation "M" => densityModel L b

variable (r : L.Y.carrier → ℝ) (hr : ContMDiff 𝓘(ℝ,L.Y.model) 𝓘(ℝ,ℝ) ∞ r)

open SuspendedMetric.Kahler
attribute [local instance] structureAction tensorAction

include hr in
theorem correction_smooth :
    ContMDiff 𝓘(ℝ,(space L.Y b).model) 𝓘(ℝ,ℝ) ∞ (r ∘ back L.Y b) := by
  apply hr.comp
  exact contMDiffOn_univ.mp
    (smoothOn_of_complex isOpen_univ (holomorphic_smoothOn isOpen_univ
      (back_diff L.Y b).mdifferentiableOn))

theorem correction_invariant (hi : ∀ k : m.group, ∀ y, r (L.act k.val y) = r y) :
    ∀ k : (matrix L b m).group, ∀ y,
      (r ∘ back L.Y b) ((L').act k.val y) = (r ∘ back L.Y b) y := by
  intro k y
  have hk : k.val ∈ (stabilizer (L') (matrix L b m).form : Set (L').G.Points) := k.property
  rw [sameStabilizer] at hk
  change k.val ∈ metricStabilizer L.G (space L.Y b) (action L b) (metric L.Y b m.form) at hk
  rw [metric_stabilizer,← sameStabilizer] at hk
  exact (congrArg (r ∘ back L.Y b) (action_apply L b k.val y)).trans (hi ⟨k.val,hk⟩ _)

include hr in
theorem density_transported {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [FiniteDimensional ℂ A] (T : A ≃ₗ[ℂ] W) {l : ℝ}
    (ke : PositiveDensity L m.form r (T.trans (M).toLinearEquiv) l) :
    PositiveDensity (L') (matrix L b m).form (r ∘ back L.Y b) T l := by
  let C := T.trans (M).toLinearEquiv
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
      (congrArg (densityModel L b) (real_derivative hc hr u).symm))
  have hj : Function.Injective (D V V ψ (M z)) := by
    intro u v h
    obtain ⟨r,rfl⟩ := (M).surjective u
    obtain ⟨s,rfl⟩ := (M).surjective v
    rw [hd.self_of_nhds,hd.self_of_nhds] at h
    exact congrArg (densityModel L b) (hi ((M).injective h))
  have hy (x : W) : ψ (M x) = back L.Y b (φ x) := by
    exact congrArg (fun t => back L.Y b (φ t)) ((M).symm_apply_apply x)
  have he : (fun x => coefficientLog (L') (matrix L b m).form T φ x +
      r (back L.Y b (φ x))) =ᶠ[𝓝 z]
      (fun y => coefficientLog L m.form C ψ y + (r ∘ ψ) y) ∘ densityModel L b := by
    filter_upwards [hd] with x hx
    change Real.log (weight (fun u v => m.form.eval (back L.Y b (φ x),
      M (D W W φ x (T u)),M (D W W φ x (T v))))) + r (back L.Y b (φ x)) =
      Real.log (weight (fun u v => m.form.eval (ψ (M x),
        D V V ψ (M x) (M (T u)),D V V ψ (M x) (M (T v))))) + r (ψ (M x))
    simp only [hx,hy]
  have hs := coefficientLog_smooth L m.form m.kahler C hψ hj
  have hr' : ContDiffAt ℝ ∞ (r ∘ ψ) (M z) := by
    obtain ⟨U,hU,hUo,hUz⟩ := mem_nhds_iff.mp hψ
    have hf : MDifferentiableOn J J ψ U := fun _ hx => (hU hx).mdifferentiableWithinAt
    have hd := smoothOn_of_complex hUo (holomorphic_smoothOn hUo hf)
    exact contMDiffAt_iff_contDiffAt.mp ((hr _).comp _ (hd.contMDiffAt (hUo.mem_nhds hUz)))
  have hl := ke ψ (M z) hψ hj (M a) (M w)
  rw [hd.self_of_nhds,hd.self_of_nhds,hy] at hl
  change -(4 * Real.pi)⁻¹ * levi (fun x =>
    coefficientLog (L') (matrix L b m).form T φ x + r (back L.Y b (φ x))) z ![a,w] = _
  have hu : fderiv ℝ (densityModel L b) z = (M).toContinuousLinearMap.restrictScalars ℝ :=
    ((M).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.fderiv
  have hv : ((M).toContinuousLinearMap.restrictScalars ℝ) ∘ ![a,w] = ![M a,M w] := by
    funext i
    fin_cases i <;> rfl
  rw [levi_congr he,levi_pull (hs.add hr') (M).contDiff.contDiffAt,hu,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,hv]
  exact hl


variable {K₀ : KahlerBase.{0}} {L₀ : ReductiveOfKahlerType K₀}
    (m₀ : MatrixMetric L₀) (r₀ : L₀.Y.carrier → ℝ)
    (hr₀ : ContMDiff 𝓘(ℝ,L₀.Y.model) 𝓘(ℝ,ℝ) ∞ r₀)

include hr₀ in
theorem euclidean_density {l : ℝ} (ke : PositiveDensity L₀ m₀.form r₀ (standardFrame L₀) l) :
    let _ := (hilbert L₀).aligned
    PositiveDensity (standard L₀) (matrix L₀ (euclidean L₀) m₀).form
      (r₀ ∘ back L₀.Y (euclidean L₀)) (LinearEquiv.refl ℂ _) l := by
  let _ := (hilbert L₀).aligned
  exact density_transported L₀ (euclidean L₀) m₀ r₀ hr₀ (LinearEquiv.refl ℂ _) ke

end NonlinearBKNMorphism.Rechart
