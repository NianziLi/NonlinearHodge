import ComplexFiberBundle.Geometry.PeriodMaps.PeriodQuotientTopology
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Holomorphic logarithmic coordinates on the rank-one period quotient -/

noncomputable section

open Topology

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

private def scale : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem scale_ne : scale ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

private theorem hasStrictDeriv_periodExp (z : ℂ) :
    HasStrictDerivAt periodExp (periodExp z * scale) z := by
  exact (Complex.hasStrictDerivAt_exp _).comp z
    (by simpa using! (hasStrictDerivAt_id z).const_mul scale)

private theorem deriv_periodExp_ne (z : ℂ) : periodExp z * scale ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) scale_ne

/-- The normalized exponential as a biholomorphic chart near any chosen
lift of a logarithmic period. -/
def localPeriodExp (z : ℂ) : OpenPartialHomeomorph ℂ ℂ :=
  ((hasStrictDeriv_periodExp z).hasStrictFDerivAt_equiv (deriv_periodExp_ne z)).toOpenPartialHomeomorph periodExp

theorem localPeriodExp_center (z : ℂ) : z ∈ (localPeriodExp z).source :=
  ((hasStrictDeriv_periodExp z).hasStrictFDerivAt_equiv (deriv_periodExp_ne z)).mem_toOpenPartialHomeomorph_source

theorem localPeriodExp_apply (z t : ℂ) : localPeriodExp z t = periodExp t := rfl

theorem localPeriodExp_inverse_holomorphic (z t : ℂ) (ht : t ∈ (localPeriodExp z).target) :
    DifferentiableAt ℂ (localPeriodExp z).symm t :=
  ((localPeriodExp z).hasStrictDerivAt_symm ht (deriv_periodExp_ne _)
    (hasStrictDeriv_periodExp ((localPeriodExp z).symm t))).hasDerivAt.differentiableAt

variable {k : ℕ}
local notation "R" => (Fin k → ℝ)
local notation "Z" => (Fin k → ℂ)
local notation "U" => (Fin k → ℂˣ)

/-- The actual quotient maps onto the open subset of nonvanishing coordinate
vectors in the complex tangent model. -/
def quotientCoordinates (Y : R ≃ₗ[ℝ] R) (X : R →ₗ[ℝ] R) :
    Quotient (periodLattice Y X) → Z × Z :=
  fun x => let u := latticeHomeomorphUnits Y X x
           (fun i => (u.1 i).val, fun i => (u.2 i).val)

theorem quotientCoordinates_openEmbedding (Y : R ≃ₗ[ℝ] R) (X : R →ₗ[ℝ] R) :
    IsOpenEmbedding (quotientCoordinates Y X) := by
  let c : U → Z := fun x i => (x i).val
  have hc : IsOpenEmbedding c := by
    apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    refine ⟨Continuous.piMap fun _ => Units.continuous_val, ?_, ?_⟩
    · intro x y e
      exact funext fun i => Units.ext (congrFun e i)
    · exact IsOpenMap.piMap (fun _ => Units.isOpenEmbedding_val.isOpenMap)
        (Filter.eventually_cofinite.mpr (Set.toFinite _))
  exact (hc.prodMap hc).comp (latticeHomeomorphUnits Y X).isOpenEmbedding

/-- Exponentiated coordinates on the whole quotient, with its quotient topology. -/
def quotientChart (Y : R ≃ₗ[ℝ] R) (X : R →ₗ[ℝ] R) :
    OpenPartialHomeomorph (Quotient (periodLattice Y X)) (Z × Z) :=
  (quotientCoordinates_openEmbedding Y X).toOpenPartialHomeomorph _

theorem quotientChart_apply_mk (Y : R ≃ₗ[ℝ] R) (X : R →ₗ[ℝ] R) (v : Coordinates R) :
    quotientChart Y X (Quotient.mk _ v) =
    (fun i => periodExp (complexCoordinate (period Y X v).1 i),
     fun i => periodExp (complexCoordinate (period Y X v).2 i)) := rfl

private def exponentChart (z : Z) : OpenPartialHomeomorph Z Z :=
  OpenPartialHomeomorph.pi fun i => localPeriodExp (z i)

private theorem exponentChart_holomorphic (z t : Z) : DifferentiableAt ℂ (exponentChart z) t := by
  apply differentiableAt_pi.mpr
  intro i
  have ev : DifferentiableAt ℂ (fun w : Z => w i) t := (ContinuousLinearMap.proj i : Z →L[ℂ] ℂ).differentiableAt
  change DifferentiableAt ℂ (periodExp ∘ (fun w : Z => w i)) t
  exact (hasStrictDeriv_periodExp (t i)).hasDerivAt.differentiableAt.comp t ev

private theorem exponentChart_inverse (z t : Z) (ht : t ∈ (exponentChart z).target) :
    DifferentiableAt ℂ (exponentChart z).symm t := by
  apply differentiableAt_pi.mpr
  intro i
  have ev : DifferentiableAt ℂ (fun w : Z => w i) t := (ContinuousLinearMap.proj i : Z →L[ℂ] ℂ).differentiableAt
  change DifferentiableAt ℂ ((localPeriodExp (z i)).symm ∘ (fun w : Z => w i)) t
  exact (localPeriodExp_inverse_holomorphic (z i) (t i) (ht i trivial)).comp t ev

/-- Change from the lifted logarithmic coordinates (ξ,η) to the quotient
chart around any chosen logarithmic period vector. -/
def logToQuotientChart (z : Z × Z) : OpenPartialHomeomorph (Z × Z) (Z × Z) :=
  (exponentChart z.1).prod (exponentChart z.2)

theorem logToQuotientChart_center (z : Z × Z) : z ∈ (logToQuotientChart z).source :=
  ⟨fun i _ => localPeriodExp_center (z.1 i), fun i _ => localPeriodExp_center (z.2 i)⟩

theorem logToQuotientChart_biholomorphic (z : Z × Z) :
    DifferentiableOn ℂ (logToQuotientChart z) (logToQuotientChart z).source ∧
    DifferentiableOn ℂ (logToQuotientChart z).symm (logToQuotientChart z).target := by
  constructor
  · intro x _
    exact (((exponentChart_holomorphic z.1 x.1).comp x differentiableAt_fst).prodMk
      ((exponentChart_holomorphic z.2 x.2).comp x differentiableAt_snd)).differentiableWithinAt
  · intro x hx
    exact (((exponentChart_inverse z.1 x.1 hx.1).comp x differentiableAt_fst).prodMk
      ((exponentChart_inverse z.2 x.2 hx.2).comp x differentiableAt_snd)).differentiableWithinAt

/-- On actual representatives, exponentiation of their logarithmic periods
is exactly the global quotient chart. -/
theorem logToQuotientChart_rep (Y : R ≃ₗ[ℝ] R) (X : R →ₗ[ℝ] R)
    (z : Z × Z) (v : Coordinates R) :
    logToQuotientChart z (complexCoordinate (period Y X v).1, complexCoordinate (period Y X v).2) =
      quotientChart Y X (Quotient.mk _ v) := rfl

end NonlinearHodge.PaperGeometry.PeriodCoordinates
