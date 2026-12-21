import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCoefficientJet
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatWeightedLaplacian

noncomputable section
open Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
open Parabolic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Transport of a single heat equation under a spatial isometry and a
time-independent operator field. The source term transforms by the
value of the operator, while its derivatives enter the residual. -/
theorem coefficientEquation {g h : E → Bil E}
    {c d : E → Fin (Module.finrank ℝ E) → E} {T : E → F →L[ℝ] F}
    {φ : E → E} {w : E × ℝ → F} {x : E} {t : ℝ} {u r : F}
    (hg : ContDiffAt ℝ ∞ g x) (hh : ContDiffAt ℝ ∞ h (φ x))
    (hT : ContDiffAt ℝ ∞ T x) (hφ : ContDiffAt ℝ ∞ φ x)
    (hm : ∀ᶠ y in 𝓝 x, ∀ v b, g y v b = h (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y b))
    (hc : SpatialFrame g x (c x)) (hd : SpatialFrame h (φ x) (d (φ x)))
    (hw : ContDiffAt ℝ 2 (fun z => w (z,t)) (φ x))
    (ht : HasDerivAt (fun s => w (φ x,s))
      (metricLaplacian h (fun z => w (z,t)) (φ x) (d (φ x)) + u + r) t) :
    let W := fun z : E × ℝ => T z.1 (w (φ z.1,z.2))
    let b := coefficientJet g c T φ x (w (φ x,t),fderiv ℝ (fun z => w (z,t)) (φ x),r)
    W (x,t) = b.1 ∧ fderiv ℝ (fun z => W (z,t)) x = b.2.1 ∧
      HasDerivAt (fun s => W (x,s))
        (metricLaplacian g (fun z => W (z,t)) x (c x) + T x u + b.2.2) t := by
  intro W b
  let f := fun z => w (z,t)
  have hcomp : ContDiffAt ℝ 2 (f ∘ φ) x := hw.comp (f := φ) x (hφ.of_le (by simp))
  have hD : fderiv ℝ (f ∘ φ) x = (fderiv ℝ f (φ x)).comp (fderiv ℝ φ x) :=
    fderiv_comp x (hw.differentiableAt (by norm_num)) (hφ.differentiableAt (by simp))
  refine ⟨rfl,?_,?_⟩
  · change fderiv ℝ (fun z => T z ((f ∘ φ) z)) x = _
    rw [fderiv_clm_apply (hT.differentiableAt (by simp))
      (hcomp.differentiableAt (by norm_num)), hD]
    rfl
  · have htime := (T x).hasFDerivAt.comp_hasDerivAt t ht
    refine htime.congr_deriv ?_
    change T x (metricLaplacian h f (φ x) (d (φ x)) + u + r) =
      metricLaplacian g (fun z => T z ((f ∘ φ) z)) x (c x) + T x u +
        (T x r - metricLaplacian g T x (c x) (f (φ x)) -
          (2 : ℝ) • ∑ i, fderiv ℝ T x (c x i) (fderiv ℝ f (φ x) (fderiv ℝ φ x (c x i))))
    rw [metricLaplacian_apply g (c x) (hT.of_le (by simp)) hcomp,
      metricLaplacian_pullback (f := f) hφ hg hh hm hc hd hw, hD]
    simp only [map_add, ContinuousLinearMap.comp_apply, Function.comp_apply]
    abel

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
