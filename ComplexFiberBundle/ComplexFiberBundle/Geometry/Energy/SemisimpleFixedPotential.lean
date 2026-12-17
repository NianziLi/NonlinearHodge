import ComplexFiberBundle.Geometry.Energy.EnergyLeviCoordinateChange
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Smoothness and closedness of the Levi form in fixed coordinates

For a constant endomorphism the argument works on any real normed space.
The product version specializes the endomorphism to the direct sum of
the base and fiber structures.
-/

noncomputable section

open scoped ContDiff Manifold

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option maxSynthPendingDepth 5
set_option maxHeartbeats 1200000

variable {L H P : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] {IP : ModelWithCorners ℝ L H}
  [TopologicalSpace P] [ChartedSpace H P] {p : P}

namespace FixedPotential

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The one-form associated to a potential and a constant endomorphism. -/
def oneForm (E : X → ℝ) (K : X →L[ℝ] X) (z : X) : X →L[ℝ] ℝ :=
  -((fderiv ℝ E z).comp K)

/-- Half the exterior derivative of the potential one-form. -/
def twoForm (E : X → ℝ) (K : X →L[ℝ] X) (z : X) : X →L[ℝ] X →L[ℝ] ℝ :=
  let D := fderiv ℝ (oneForm E K) z
  (2 : ℝ)⁻¹ • (D - D.flip)

variable (K : X →L[ℝ] X) {E : X → ℝ} {z : X}

theorem oneForm_smooth (hE : ContDiffAt ℝ ∞ E z) : ContDiffAt ℝ ∞ (oneForm E K) z :=
  ((hE.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const).neg

theorem twoForm_smooth (hE : ContDiffAt ℝ ∞ E z) : ContDiffAt ℝ ∞ (twoForm E K) z := by
  let D := fderiv ℝ (oneForm E K)
  let swap := (ContinuousLinearMap.flipₗᵢ ℝ X X ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hD : ContDiffAt ℝ ∞ D z := (oneForm_smooth K hE).fderiv_right (by simp)
  have hswap : ContDiff ℝ ∞ (swap : (X →L[ℝ] X →L[ℝ] ℝ) → (X →L[ℝ] X →L[ℝ] ℝ)) :=
    swap.contDiff
  change ContDiffAt ℝ ∞ (fun q => (2 : ℝ)⁻¹ • (D q - swap (D q))) z
  exact (hD.sub (hswap.contDiffAt.comp z hD)).const_smul _

/-- Symmetry in the two derivative slots cancels the six terms in
the cyclic sum, without a finite-dimensionality hypothesis. -/
theorem twoForm_closed (hE : ContDiffAt ℝ ∞ E z) (a b c : X) :
    RelativeSymplectic.exterior (twoForm E K) z a b c = 0 := by
  let D := fderiv ℝ (oneForm E K)
  let swap := (ContinuousLinearMap.flipₗᵢ ℝ X X ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hD : ContDiffAt ℝ ∞ D z := (oneForm_smooth K hE).fderiv_right (by simp)
  have dD := (hD.differentiableAt (by simp)).hasFDerivAt
  have d : HasFDerivAt (twoForm E K)
      ((2 : ℝ)⁻¹ • (fderiv ℝ D z - swap.comp (fderiv ℝ D z))) z :=
    (dD.sub (swap.hasFDerivAt.comp z dD)).const_smul (2 : ℝ)⁻¹
  have symm (u v : X) : fderiv ℝ D z u v = fderiv ℝ D z v u :=
    ((oneForm_smooth K hE).isSymmSndFDerivAt (by simp)).eq u v
  have evaluate (u v w : X) :
      fderiv ℝ (twoForm E K) z u v w =
        (2 : ℝ)⁻¹ * (fderiv ℝ D z u v w - fderiv ℝ D z u w v) := by
    rw [d.fderiv]
    rfl
  unfold RelativeSymplectic.exterior
  rw [evaluate, evaluate, evaluate, symm b a, symm c a, symm c b]
  ring

theorem twoForm_apply_smooth {f u v : P → X} (hE : ContDiffAt ℝ ∞ E (f p))
    (hf : ContMDiffAt IP 𝓘(ℝ,X) ∞ f p)
    (hu : ContMDiffAt IP 𝓘(ℝ,X) ∞ u p) (hv : ContMDiffAt IP 𝓘(ℝ,X) ∞ v p) :
    ContMDiffAt IP 𝓘(ℝ,ℝ) ∞ (fun t => twoForm E K (f t) (u t) (v t)) p :=
  (((twoForm_smooth K hE).contMDiffAt.comp p hf).clm_apply hu).clm_apply hv

end FixedPotential

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (I : B →L[ℝ] B) (J : V →L[ℝ] V) {E : B × V → ℝ} {z : B × V}

theorem energyLeviTwoForm_fixed_smooth (hE : ContDiffAt ℝ ∞ E z) :
    ContDiffAt ℝ ∞ (energyLeviTwoForm E I (fun _ => J)) z :=
  FixedPotential.twoForm_smooth (I.prodMap J) hE

theorem energyLeviTwoForm_fixed_closed (hE : ContDiffAt ℝ ∞ E z) (a b c : B × V) :
    RelativeSymplectic.exterior (energyLeviTwoForm E I (fun _ => J)) z a b c = 0 :=
  FixedPotential.twoForm_closed (I.prodMap J) hE a b c

theorem energyLeviTwoForm_fixed_apply_smooth {f u v : P → B × V}
    (hE : ContDiffAt ℝ ∞ E (f p)) (hf : ContMDiffAt IP 𝓘(ℝ,B × V) ∞ f p)
    (hu : ContMDiffAt IP 𝓘(ℝ,B × V) ∞ u p) (hv : ContMDiffAt IP 𝓘(ℝ,B × V) ∞ v p) :
    ContMDiffAt IP 𝓘(ℝ,ℝ) ∞ (fun t => energyLeviTwoForm E I (fun _ => J) (f t) (u t) (v t)) p :=
  FixedPotential.twoForm_apply_smooth (I.prodMap J) hE hf hu hv

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
