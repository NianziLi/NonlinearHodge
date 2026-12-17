import ComplexFiberBundle.Geometry.HodgeVariation.GraphPeriodCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.LocalPeriodTwist
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold Matrix
open NonlinearHodge.PaperGeometry.PeriodCoordinates
open NzLean.VariationNonabelianHodgeStructure.PeriodCharts
namespace ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {k : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def horizontal (π : E → MarkedPeriodMatrix k) (b ξ : E) (w : Two k)
    (t : ℂ) (Y : Two k) : Prop :=
  fderiv ℂ (fun u => logFlat (π u) t w) b (t • ξ) + logFlat (π b) t Y = 0

def residue (π : E → MarkedPeriodMatrix k) (b ξ : E) (w : Two k) : Two k :=
  (-(scale • mat (fderiv ℂ π b ξ) w.2),0)

theorem residue_eq (π : E → MarkedPeriodMatrix k) (b ξ : E) (w : Two k) :
    (0,residue π b ξ w) = periodCotangentTheta π (b,w) ξ := by
  rw [periodCotangentTheta_apply]
  simp [residue,scale,mat_apply,Matrix.mulVec,dotProduct,funext_iff]

theorem scaled_deriv (π : E → MarkedPeriodMatrix k) (b ξ : E) (hπ : DifferentiableAt ℂ π b)
    (w : Two k) {t : ℂ} (ht : t ≠ 0) :
    fderiv ℂ (fun u => logFlat (π u) t w) b (t • ξ) =
      (0, scale • mat (fderiv ℂ π b ξ) w.2) := by
  let A := matrixAction w.2
  have hA : HasFDerivAt (fun u => mat (π u) w.2) (A.comp (fderiv ℂ π b)) b := by
    refine (A.hasFDerivAt.comp b hπ.hasFDerivAt).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun y => (matrixAction_apply _ _).symm
  have h := (hasFDerivAt_const (𝕜 := ℂ) (-(t⁻¹ • scale • w.2)) b).prodMk
    ((hasFDerivAt_const w.1 b).add ((hA.const_smul scale).const_smul t⁻¹))
  simp only [Pi.add_apply,Pi.smul_apply] at h
  unfold logFlat
  rw [h.fderiv]
  simp [A,matrixAction_apply,smul_inv_smul₀ ht]

theorem horizontal_iff (π : E → MarkedPeriodMatrix k) (b ξ : E) (hπ : DifferentiableAt ℂ π b)
    (w : Two k) {t : ℂ} (ht : t ≠ 0) (Y : Two k) :
    horizontal π b ξ w t Y ↔ Y = residue π b ξ w := by
  rw [horizontal,scaled_deriv π b ξ hπ w ht,add_eq_zero_iff_eq_neg']
  have e : logFlat (π b) t (residue π b ξ w) = -(0,scale • mat (fderiv ℂ π b ξ) w.2) := by
    simp [residue,logFlat]
  rw [← e,(logFlat_injective _ ht).eq_iff]

theorem unique_lift (π : E → MarkedPeriodMatrix k) (b ξ : E) (hπ : DifferentiableAt ℂ π b)
    (w : Two k) (Y : ℂ → Two k) (hY : ContinuousAt Y 0)
    (he : ∀ t : ℂ, t ≠ 0 → horizontal π b ξ w t (Y t)) :
    Y = fun _ => residue π b ξ w := by
  funext t
  by_cases ht : t = 0
  · subst t
    apply tendsto_nhds_unique (hY.tendsto.mono_left
      (show 𝓝[≠] (0 : ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    apply (tendsto_const_nhds (x := residue π b ξ w)).congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact ((horizontal_iff π b ξ hπ w hu (Y u)).mp (he u hu)).symm
  · exact (horizontal_iff π b ξ hπ w ht _).mp (he t ht)

end ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
end
