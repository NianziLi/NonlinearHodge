import ComplexFiberBundle.Geometry.Mabuchi.ShiftAxis

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}


open Metric Real

open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
open private secondChain from ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def offset (L : E →L[ℝ] F) (x : E) (y : F) (q : E) : F :=
  y + L (q-x)

@[simp] theorem offset_self (L : E →L[ℝ] F) (x : E) (y : F) :
    offset L x y x = y := by simp [offset]

theorem offset_smooth (L : E →L[ℝ] F) (x : E) (y : F) :
    ContDiff ℝ ∞ (offset L x y) :=
  contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))

@[simp] theorem offset_deriv (L : E →L[ℝ] F) (x : E) (y : F) (q : E) :
    fderiv ℝ (offset L x y) q = L := by
  have h : HasFDerivAt (offset L x y) (L.comp (ContinuousLinearMap.id ℝ E)) q :=
    (L.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const x)).const_add y
  exact h.fderiv

theorem offset_comp_deriv {f : F → ℝ} (L : E →L[ℝ] F) (x : E)
    {y : F} (hf : ContDiffAt ℝ ∞ f y) :
    fderiv ℝ (f ∘ offset L x y) x = (fderiv ℝ f y).comp L := by
  rw [fderiv_comp x (by simpa only [offset_self] using hf.differentiableAt (by simp) :
      DifferentiableAt ℝ f (offset L x y x))
    ((offset_smooth _ _ _).differentiable (by simp) _),offset_self,offset_deriv]

theorem offset_hessian {f : F → ℝ} (L : E →L[ℝ] F) (x : E)
    {y : F} (hf : ContDiffAt ℝ ∞ f y) (v : E) :
    fderiv ℝ (fderiv ℝ (f ∘ offset L x y)) x v v =
      fderiv ℝ (fderiv ℝ f) y (L v) (L v) := by
  rw [secondChain f _ _ (by simpa only [offset_self] using hf)
    (offset_smooth _ _ _).contDiffAt]
  simp only [offset_self,offset_deriv, show fderiv ℝ (offset L x y) = fun _ => L from
    funext (offset_deriv L x y), fderiv_const_apply]
  simp

theorem weighted_hessian {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (a b : ℝ) (v : E) :
    fderiv ℝ (fderiv ℝ (fun y => a*f y + b*g y)) x v v =
      a * fderiv ℝ (fderiv ℝ f) x v v + b * fderiv ℝ (fderiv ℝ g) x v v := by
  have e : fderiv ℝ (fun y => a*f y + b*g y) =ᶠ[𝓝 x]
      a • fderiv ℝ f + b • fderiv ℝ g := by
    filter_upwards [((hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)),
      ((hg.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with y h₁ h₂
    exact ((((h₁.differentiableAt (by simp)).hasFDerivAt.const_smul a).add
      ((h₂.differentiableAt (by simp)).hasFDerivAt.const_smul b)).fderiv)
  have hdf := (hf.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt
    (by simp)
  have hdg := (hg.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt
    (by simp)
  rw [e.fderiv_eq,((hdf.hasFDerivAt.const_smul a).add
    (hdg.hasFDerivAt.const_smul b)).fderiv]
  rfl
end

def slopePair (a b : ℝ) (f g : SpaceTime n → ℝ) (x d : SpaceTime n) :
    SpaceTime n →L[ℝ] ℝ :=
  a • fderiv ℝ f (x+d) + b • fderiv ℝ g (x-d)

def variationAxis (K P p : ℝ) (A B : SpaceTime n →L[ℝ] ℝ) :
    StripTangent n →L[ℝ] ℂ :=
  axisLinear ((-(p*(1+K*P))⁻¹) • (B + K • A))

/-- The two spatial-time velocities in an affine holomorphic variation. -/
def plusDirection (d : SpaceTime n) (ℓ : StripTangent n →L[ℝ] ℂ) :
    StripTangent n →L[ℝ] SpaceTime n :=
  ContinuousLinearMap.fst ℝ _ _ + (shiftLinear d).comp ℓ

def minusDirection (d : SpaceTime n) (ℓ : StripTangent n →L[ℝ] ℂ) :
    StripTangent n →L[ℝ] SpaceTime n :=
  ContinuousLinearMap.fst ℝ _ _ - (shiftLinear d).comp ℓ

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
