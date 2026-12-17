import ComplexFiberBundle.Geometry.HodgeVariation.GaugeJetBound
import ComplexFiberBundle.Geometry.HodgeVariation.LocalPartialBound

noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
open PlanarDolbeault

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- Constant real directional derivatives commute with the planar
antiholomorphic derivative by symmetry of the real Hessian. -/
theorem dbar_direction {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) (v : ℂ) :
    dbar (fun x => fderiv ℝ f x v) z = fderiv ℝ (dbar f) z v := by
  have hs : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.fderiv_right (by simp)
  let H := fderiv ℝ (fderiv ℝ f) z
  let E := fun w : ℂ => (ContinuousLinearMap.apply ℝ ℂ w).comp H
  have he (w : ℂ) : HasFDerivAt (fun x => fderiv ℝ f x w) (E w) z :=
    (ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp z
      (hs.differentiableAt (by simp)).hasFDerivAt
  have hb : HasFDerivAt (dbar f) ((2 : ℂ)⁻¹ • (E 1 + I • E I)) z :=
    ((he 1).add ((he I).const_smul I)).const_smul ((2 : ℂ)⁻¹)
  rw [hb.fderiv,dbar,(he v).fderiv]
  change (2 : ℂ)⁻¹ • (H 1 v + I • H I v) = (2 : ℂ)⁻¹ • (H v 1 + I • H v I)
  have hh := hf.isSymmSndFDerivAt (by simp)
  unfold H
  rw [hh 1 v,hh I v]

theorem dbar_spatial {f : ℂ → ℂ} {z : ℂ} (hf : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ f x)
    (l : List ℂ) : dbar (spatial l f) z = spatial l (dbar f) z := by
  induction l generalizing z with
  | nil => rfl
  | cons v l ih =>
    have he : dbar (spatial l f) =ᶠ[𝓝 z] spatial l (dbar f) := by
      filter_upwards [hf.eventually_nhds] with w hw
      exact ih hw
    rw [spatial,spatial,dbar_direction (spatial_smooth hf.self_of_nhds l),he.fderiv_eq]

/-- Gain one uniform local L² derivative. The commutation identity is
only needed on the given open set. Compact restrictions see no exterior
values of the representatives. -/
theorem JetBound.raise {U : Set ℂ} {k : ℕ} {f : ℕ → ℂ → ℂ} (hU : IsOpen U)
    (hf : JetBound U k f) (hd : JetBound U k (fun n => dbar (f n))) :
    JetBound U (k+1) f := by
  refine ⟨hf.1,?_⟩
  intro l hl
  cases l with
  | nil => exact hf.order_zero
  | cons v l =>
    have hk : l.length ≤ k := Nat.le_of_succ_le_succ hl
    refine local_fderiv_bounded U hU (fun n => spatial l (f n))
      (fun n z hz => spatial_smooth (hf.1 n z hz) l) (hf.2 l hk) ?_ v
    intro K hK hs
    obtain ⟨C,hC⟩ := hd.2 l hk K hK hs
    refine ⟨C,fun n => ?_⟩
    rw [← toReal_eLpNorm,eLpNorm_congr_ae (g := spatial l (dbar (f n)))
      ((ae_restrict_mem hK.measurableSet).mono fun z hz =>
        dbar_spatial ((hU.eventually_mem (hs hz)).mono (hf.1 n)) l)]
    exact hC n

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
end
