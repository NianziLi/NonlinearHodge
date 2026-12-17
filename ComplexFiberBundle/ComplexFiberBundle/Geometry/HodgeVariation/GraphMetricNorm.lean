import ComplexFiberBundle.Geometry.HodgeVariation.RankOneTwistedSimpson

/-! The operator norm for the Hodge metric uses the vertical inner
product throughout. -/
noncomputable section
open NonlinearHodge.PaperGeometry.PeriodCoordinates
open NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
namespace ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {k : ℕ}
local notation "C" => Coordinates (Fin k → ℝ)
variable (X : FamilyEnd k) (Y : (FamilyEnd k)ˣ) (Q : RealForm k)

def hodgeOpNorm (T : C →ₗ[ℝ] C) : ℝ :=
  sSup (Set.range fun v : {z : C // z ≠ 0} =>
    Real.sqrt (metric X Y Q (T v.val) (T v.val) / metric X Y Q v.val v.val))

theorem sub_twist (v : C) :
    (A Y - B : C →ₗ[ℝ] C) v = Real.sqrt 2 • A Y (beta Y v) := by
  change A Y v - B v =
    Real.sqrt 2 • A Y ((Real.sqrt 2)⁻¹ • (v + A Y (B v)))
  rw [map_smul,smul_inv_smul₀ (by positivity),map_add]
  rw [show A Y (A Y (B v)) = -(B v) from
    structureA_sq (ContinuousLinearEquiv.ofUnit Y).toLinearEquiv (B v)]
  exact sub_eq_add_neg _ _

theorem metric_sub (hs : ∀ x y, Q x y = -Q y x) (hc : Compatible Q X Y) (v w : C) :
    metric X Y Q ((A Y - B : C →ₗ[ℝ] C) v) ((A Y - B : C →ₗ[ℝ] C) w) = 2 * metric X Y Q v w := by
  have sm (c : ℝ) (a b : C) :
      metric X Y Q (c • a) (c • b) = c * c * metric X Y Q a b := by
    simp only [metric,logMetric,map_smul,smul_apply,smul_eq_mul]
    ring
  rw [sub_twist,sub_twist,sm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2),
    metric_A,metric_beta X Y Q hs hc]

theorem norm_sub (hk : 0 < k) (hs : ∀ x y, Q x y = -Q y x) (hc : Compatible Q X Y) :
    hodgeOpNorm X Y Q (A Y - B : C →ₗ[ℝ] C) = Real.sqrt 2 := by
  let T : C →ₗ[ℝ] C := A Y - B
  let f := fun v : {z : C // z ≠ 0} =>
    Real.sqrt (metric X Y Q (T v.val) (T v.val) / metric X Y Q v.val v.val)
  have e (v : {z : C // z ≠ 0}) : f v = Real.sqrt 2 := by
    have hp := metric_pos X Y Q hc v.property
    dsimp only [f,T]
    rw [metric_sub X Y Q hs hc,mul_div_cancel_right₀ _ hp.ne']
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have he : Set.range f = {Real.sqrt 2} := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact e v
    · intro hx
      obtain ⟨v,hv⟩ := exists_ne (0 : C)
      exact ⟨⟨v,hv⟩,(e _).trans (Set.mem_singleton_iff.mp hx).symm⟩
  change sSup (Set.range f) = _
  rw [he,csSup_singleton]

end ComplexFiberBundle.Geometry.PeriodMaps.CurveRank
end