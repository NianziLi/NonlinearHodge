import NonlinearBKNMorphism.Geometry.Correspondence.VolumeQuotient

/-!
# Pullback of a density relative to an invariant metric
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover.RicciVolume

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open ProjectiveMonodromy RicciGenerator HarmonicMetric.DetMetric Coupling.Global
open Subfibrations SuspendedMetric.Kahler Filter Set
open scoped Manifold ContDiff Topology
open private real_derivative from NonlinearBKNMorphism.Geometry.Correspondence.SuspendedKahler
open private coefficientLog coefficientLog_smooth smooth_parameter from NonlinearBKNMorphism.Geometry.Correspondence.RicciFrames

universe u
attribute [local instance] structureAction tensorAction realModel realTower realManifold
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
  {g f : SuspendedMetric.Tensor L.Y}
  (hg : SuspendedMetric.Kahler L.Y g) (hf : SuspendedMetric.Kahler L.Y f)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (b : E ≃ₗ[ℂ] L.Y.model)

local notation "Y" => L.Y.carrier
local notation "V" => L.Y.model
local notation "J" => 𝓘(ℂ,V)
local notation "R" => 𝓘(ℝ,V)

def relativeLog (g f : SuspendedMetric.Tensor L.Y) (w : Y → ℝ) : Y → ℝ :=
  (logVolume L g b - logVolume L f b) + w

include hg hf in
theorem relativeLog_smooth {w : Y → ℝ} (hw : ContMDiff R 𝓘(ℝ,ℝ) ∞ w) :
    ContMDiff R 𝓘(ℝ,ℝ) ∞ (relativeLog L b g f w) :=
  (smooth_quotient L hg hf b).add hw

variable {a : L.G.Points}

include hf in
theorem log_preserved (ha : a ∈ stabilizer L f) (y : Y) :
    logVolume L f b (L.act a y) + logJac (show V →L[ℂ] V from mfderiv J J (L.act a) y) =
      logVolume L f b y := by
  have hh : a ∈ metricStabilizer L.G L.Y L.action f := by
    rw [← sameStabilizer]; exact ha
  have hj : Function.Injective (show V →L[ℂ] V from mfderiv J J (L.act a) y) := by
    have h₁ : MDifferentiableAt J J (L.act a) y := actionHol L a y
    have h₂ : MDifferentiableAt J J (L.act a⁻¹) (L.act a y) := actionHol L a⁻¹ _
    have he : L.act a⁻¹ ∘ L.act a = id := funext fun z => inv_smul_smul a z
    have hh := mfderiv_comp y h₂ h₁
    rw [he,mfderiv_id] at hh
    exact Function.LeftInverse.injective (g := mfderiv J J (L.act a⁻¹) (L.act a y))
      (fun v => (DFunLike.congr_fun hh v).symm)
  rw [← (logVolume_pull L f hf b _ hj).1]
  exact congrArg (Real.log ∘ weight) (funext fun u => funext fun v => hh y (b u) (b v))

include hg hf in
theorem relativeLog_invariant (hg' : a ∈ stabilizer L g) (hf' : a ∈ stabilizer L f)
    (w : Y → ℝ) (hw : ∀ y, w (L.act a y) = w y) (y : Y) :
    relativeLog L b g f w (L.act a y) = relativeLog L b g f w y := by
  simp only [relativeLog,Pi.add_apply,Pi.sub_apply,hw]
  rw [← log_preserved L hg b hg' y, ← log_preserved L hf b hf' y,add_sub_add_right_eq_sub]

include hg hf in
theorem translated {w : Y → ℝ} {l : ℝ} (hd : PositiveDensity L g w b l)
    (ha : a ∈ stabilizer L f) {φ : V → Y} {z : V}
    (hφ : ∀ᶠ x in 𝓝 z, MDifferentiableAt J J φ x)
    (hi : Function.Injective (D V V φ z)) (u v : V) :
    -(4 * Real.pi)⁻¹ * levi (fun x => coefficientLog L f b φ x +
      relativeLog L b g f w (L.act a (φ x))) z ![u,v] =
      l * (g.eval (L.act a (φ z),D V V (L.act a) (φ z) (D V V φ z u),
        D V V (L.act a) (φ z) (D V V φ z v))).im := by
  let ψ := L.act a ∘ φ
  have hψ : ∀ᶠ x in 𝓝 z, MDifferentiableAt J J ψ x :=
    hφ.mono fun x hx => (show MDifferentiableAt J J (L.act a) (φ x) from actionHol L a _).comp x hx
  have act (d : L.G.Points) : MDifferentiable R R (L.act d) :=
    (real_smooth (actionHol L d)).mdifferentiable (by simp)
  have he : ∀ᶠ x in 𝓝 z, ∀ t : V,
      D V V ψ x t = D V V (L.act a) (φ x) (D V V φ x t) := by
    filter_upwards [smooth_parameter L hφ] with x hx t
    exact DFunLike.congr_fun (mfderiv_comp x (act a _) hx) t
  have hi' : Function.Injective (D V V ψ z) := by
    have hh := mfderiv_comp z (act a⁻¹ _) (smooth_parameter L hψ).self_of_nhds
    have h : L.act a⁻¹ ∘ ψ = φ := funext fun x => inv_smul_smul a (φ x)
    rw [h] at hh
    intro u v e
    apply hi
    exact (DFunLike.congr_fun hh u).trans ((congrArg (mfderiv R R (L.act a⁻¹) (ψ z)) e).trans
      (DFunLike.congr_fun hh v).symm)
  have hh : a ∈ metricStabilizer L.G L.Y L.action f := by
    rw [← sameStabilizer]; exact ha
  have hcoeff : coefficientLog L f b ψ =ᶠ[𝓝 z] coefficientLog L f b φ := by
    filter_upwards [he] with x hx
    simp only [coefficientLog,hx]
    apply congrArg (Real.log ∘ weight)
    funext r s
    change f.eval (a • φ x,D V V (fun y : Y => a • y) (φ x) (D V V φ x (b r)),
      D V V (fun y : Y => a • y) (φ x) (D V V φ x (b s))) = _
    rw [action_real,action_real]
    exact hh _ _ _
  have eq : (fun x => coefficientLog L g b ψ x + w (ψ x)) =ᶠ[𝓝 z]
      (fun x => coefficientLog L f b φ x + relativeLog L b g f w (L.act a (φ x))) := by
    filter_upwards [compare_coefficients L hg hf b hψ hi',hcoeff] with x hx hy
    rw [hx,hy,add_assoc]
    rfl
  have h := hd ψ z hψ hi' u v
  rw [← levi_congr eq]
  rw [he.self_of_nhds,he.self_of_nhds] at h
  exact h

end NonlinearBKNMorphism.Graphs.Suspension.PathCover.RicciVolume
