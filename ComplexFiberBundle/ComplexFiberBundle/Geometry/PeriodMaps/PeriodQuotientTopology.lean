import ComplexFiberBundle.Geometry.PeriodMaps.PeriodLattice
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodDifferential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Normed.Ring.Units

/-! # The topology of the rank-one period lattice quotient -/

noncomputable section
open Topology
namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

private def expUnit (z : ℂ) : ℂˣ := Units.mk0 (periodExp z) (Complex.exp_ne_zero _)

private theorem expUnit_continuous : Continuous expUnit := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous (fun z : ℂ => Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * z))
  fun_prop

private theorem expUnit_open : IsOpenMap expUnit := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hop : IsOpenMap (fun w : ℂ => Complex.exp (c * w)) :=
    Complex.isOpenMap_exp.comp (Homeomorph.mulLeft₀ c hc).isOpenMap
  intro U hU
  have he : expUnit '' U = Units.val ⁻¹' ((fun w : ℂ => Complex.exp (c*w)) '' U) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w,hw,rfl⟩
    · rintro ⟨w, hw, eq⟩
      exact ⟨w, hw, Units.ext eq⟩
  rw [he]
  exact (hop U hU).preimage Units.continuous_val

variable {k : ℕ}
local notation "R" => (Fin k → ℝ)
local notation "Z" => (Fin k → ℂ)

private def complexHomeomorph : R × R ≃ₜ Z where
  toFun := complexCoordinate
  invFun := fromComplex
  left_inv _ := rfl
  right_inv v := funext (complexCoordinate_fromComplex v)
  continuous_toFun := by
    apply continuous_pi
    intro i
    have hr : Continuous (fun p : R × R => p.1 i) := (continuous_apply i).comp continuous_fst
    have hi : Continuous (fun p : R × R => p.2 i) := (continuous_apply i).comp continuous_snd
    exact Complex.equivRealProdCLM.symm.continuous.comp (hr.prodMk hi)
  continuous_invFun := by unfold fromComplex; fun_prop

private def periodHomeomorph (Y : R ≃ₗ[ℝ] R) (X : R →ₗ[ℝ] R) :
    Coordinates R ≃ₜ Z × Z :=
  (periodLinearEquiv Y X).toContinuousLinearEquiv.toHomeomorph.trans
    (complexHomeomorph.prodCongr complexHomeomorph)

/-- The normalized exponential period map sends open sets to open sets. -/
theorem periodUnits_openMap (Y : R ≃ₗ[ℝ] R) (X : R →ₗ[ℝ] R) : IsOpenMap (periodUnits Y X) := by
  let m : Z → Fin k → ℂˣ := fun z i => expUnit (z i)
  have ho : IsOpenMap m := IsOpenMap.piMap (fun _ => expUnit_open) (Filter.eventually_cofinite.mpr (Set.toFinite _))
  have eq : periodUnits Y X = Prod.map m m ∘ (periodHomeomorph Y X) := rfl
  rw [eq]
  exact (ho.prodMap ho).comp (periodHomeomorph Y X).isOpenMap

/-- The normalized exponential period map is open and continuous. -/
theorem periodUnits_quotientMap (Y : R ≃ₗ[ℝ] R) (X : R →ₗ[ℝ] R) :
    IsQuotientMap (periodUnits Y X) := by
  let e := periodHomeomorph Y X
  let m : Z → Fin k → ℂˣ := fun z i => expUnit (z i)
  have hc : Continuous m := Continuous.piMap fun _ => expUnit_continuous
  have ho : IsOpenMap m := IsOpenMap.piMap (fun _ => expUnit_open) (Filter.eventually_cofinite.mpr (Set.toFinite _))
  have eq : periodUnits Y X = Prod.map m m ∘ e := rfl
  rw [eq]
  exact ((ho.prodMap ho).comp e.isOpenMap).isQuotientMap
    ((hc.prodMap hc).comp e.continuous) (eq ▸ periodUnits_surjective Y X)

/-- The bijection of the period lattice quotient is a homeomorphism for
the actual quotient topology. -/
def latticeHomeomorphUnits (Y : R ≃ₗ[ℝ] R) (X : R →ₗ[ℝ] R) :
    Quotient (periodLattice Y X) ≃ₜ (Fin k → ℂˣ) × (Fin k → ℂˣ) where
  toEquiv := latticeEquivUnits Y X
  continuous_toFun := continuous_quot_lift _ (periodUnits_quotientMap Y X).continuous
  continuous_invFun := by
    apply (periodUnits_quotientMap Y X).continuous_iff.mpr
    have h : (latticeEquivUnits Y X).symm ∘ periodUnits Y X = Quotient.mk (periodLattice Y X) :=
      funext fun x => (latticeEquivUnits Y X).symm_apply_apply (Quotient.mk _ x)
    change Continuous ((latticeEquivUnits Y X).symm ∘ periodUnits Y X)
    rw [h]
    exact continuous_quotient_mk'

end NonlinearHodge.PaperGeometry.PeriodCoordinates
