import ComplexFiberBundle.Geometry.GaugeTheory.HitchinTransportCompactness
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Prod

/-! # The transporter equation over pairs of configurations on one curve -/

noncomputable section

open scoped Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice

variable {X Y Z : Type*} [NormedRing X] [NormedAlgebra ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- Left and right multiplication of Sobolev endomorphism-valued forms.
Bounded multiplication is expressed by continuous bilinear maps. -/
structure GaugeFormMultiplication (X E : Type*) [NormedRing X] [NormedAlgebra ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] where
  left : X →L[ℂ] E →L[ℂ] E
  right : E →L[ℂ] X →L[ℂ] E
  right_mul (a : E) (g h : X) : right (right a g) h = right a (g * h)
  right_one (a : E) : right a 1 = a

variable (D : GaugeFormMultiplication X Y) (H : GaugeFormMultiplication X Z)

/-- In the two frames, the two components are the covariant Dolbeault
operator on Hom and the Higgs intertwining equation. -/
def transporterOperator (principal : X →L[ℂ] Y) (A₁ A₂ : Y) (θ₁ θ₂ : Z) :
    X →L[ℂ] Y × Z :=
  (principal + D.right A₂ - D.left.flip A₁).prod (H.right θ₂ - H.left.flip θ₁)

/-- The gauge transformation laws for the two operators imply the
transporter equation by multiplying back on the right by the gauge. -/
theorem transporterOperator_apply_eq_zero_of_gauge
    (principal : X →L[ℂ] Y) (A₁ A₂ : Y) (θ₁ θ₂ : Z) (g : Xˣ)
    (hA : A₂ = D.right (D.left g.val A₁ - principal g.val) (↑g⁻¹ : X))
    (hθ : θ₂ = H.right (H.left g.val θ₁) (↑g⁻¹ : X)) :
    transporterOperator D H principal A₁ A₂ θ₁ θ₂ g.val = 0 := by
  change (principal g.val + D.right A₂ g.val - D.left g.val A₁,
    H.right θ₂ g.val - H.left g.val θ₁) = 0
  rw [hA,hθ,D.right_mul,H.right_mul,Units.inv_mul,D.right_one,H.right_one,sub_self]
  exact Prod.ext (by change _ = (0 : Y); abel_nf) rfl

variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℂ R]

/-- A zeroth-order Dolbeault term which factors through the compact
remainder preserves the principal elliptic estimate. -/
theorem transporterOperator_estimate
    (principal : X →L[ℂ] Y) (A₁ A₂ : Y) (θ₁ θ₂ : Z)
    (J : X →L[ℂ] R) (T : R →L[ℂ] Y)
    (lowerOrder : D.right A₂ - D.left.flip A₁ = T.comp J)
    {C : NNReal} (estimate : ∀ v, ‖v‖ ≤ C * (‖principal v‖ + ‖J v‖)) :
    ∃ C' : NNReal, ∀ v, ‖v‖ ≤ C' * (‖transporterOperator D H principal A₁ A₂ θ₁ θ₂ v‖ + ‖J v‖) := by
  let F := transporterOperator D H principal A₁ A₂ θ₁ θ₂
  refine ⟨C * (‖T‖₊ + 1),?_⟩
  intro v
  have first : (F v).1 = principal v + T (J v) := by
    change (principal + D.right A₂ - D.left.flip A₁) v = _
    rw [add_sub_assoc,lowerOrder]
    rfl
  have bound : ‖principal v‖ ≤ ‖F v‖ + ‖T‖ * ‖J v‖ := calc
    ‖principal v‖ = ‖(F v).1 - T (J v)‖ := by rw [first,add_sub_cancel_right]
    _ ≤ ‖(F v).1‖ + ‖T (J v)‖ := norm_sub_le _ _
    _ ≤ ‖F v‖ + ‖T‖ * ‖J v‖ := add_le_add (le_max_left _ _) (T.le_opNorm _)
  calc
    ‖v‖ ≤ C * (‖principal v‖ + ‖J v‖) := estimate v
    _ ≤ C * ((‖T‖ + 1) * (‖F v‖ + ‖J v‖)) := by
      apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
      nlinarith only [bound,mul_nonneg (norm_nonneg T) (norm_nonneg (F v))]
    _ = (↑(C * (‖T‖₊ + 1)) : ℝ) * (‖F v‖ + ‖J v‖) := by push_cast; ring

section Families

variable {B Config : Type*} [TopologicalSpace B] [TopologicalSpace Config]

/-- The continuous family is defined only for pairs lying over the
same base point. The principal part is evaluated at their common
complex structure. -/
def transporterFamily (π : Config → B) (principal : B → X →L[ℂ] Y)
    (A : Config → Y) (θ : Config → Z) (q : {q : Config × Config // π q.1 = π q.2}) :
    X →L[ℂ] Y × Z :=
  transporterOperator D H (principal (π q.val.2)) (A q.val.2) (A q.val.1) (θ q.val.2) (θ q.val.1)

/-- The family converges in operator norm when the principal part and
the coefficients vary continuously in their Sobolev norms. -/
theorem continuous_transporterFamily
    (π : Config → B) (π_cont : Continuous π) (principal : B → X →L[ℂ] Y) (principal_cont : Continuous principal)
    (A : Config → Y) (A_cont : Continuous A) (θ : Config → Z) (θ_cont : Continuous θ) :
    Continuous (transporterFamily D H π principal A θ) := by
  let S := {q : Config × Config // π q.1 = π q.2}
  have first : Continuous (fun q : S => q.val.1) := continuous_fst.comp continuous_subtype_val
  have second : Continuous (fun q : S => q.val.2) := continuous_snd.comp continuous_subtype_val
  have covariant : Continuous (fun q : S =>
      principal (π q.val.2) + D.right (A q.val.1) - D.left.flip (A q.val.2)) :=
    ((principal_cont.comp (π_cont.comp second)).add (D.right.continuous.comp (A_cont.comp first))).sub
      (D.left.flip.continuous.comp (A_cont.comp second))
  have higgs : Continuous (fun q : S => H.right (θ q.val.1) - H.left.flip (θ q.val.2)) :=
    (H.right.continuous.comp (θ_cont.comp first)).sub (H.left.flip.continuous.comp (θ_cont.comp second))
  let pair : ((X →L[ℂ] Y) × (X →L[ℂ] Z)) ≃ₗᵢ[ℂ] (X →L[ℂ] Y × Z) :=
    ContinuousLinearMap.prodₗᵢ ℂ
  exact pair.continuous.comp (covariant.prodMk higgs)

end Families

section Properness

variable [CompleteSpace X]
  {G Config B S ι : Type*} [Group G] [PseudoMetricSpace G] [PseudoMetricSpace Config]
  [T2Space Config] [MulAction G Config] [ContinuousSMul G Config]
  [TopologicalSpace B] [T2Space B] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Properness of a determinant-one Sobolev gauge model follows from
the two gauge transformation laws, the principal elliptic estimate,
and the absence of a singular nonzero limiting intertwiner. -/
theorem properSMul_of_determinant_one_gauge_change
    (π : Config → B) (π_cont : Continuous π) (invariant : ∀ (g : G) x, π (g • x) = π x)
    (principal : B → X →L[ℂ] Y) (principal_cont : Continuous principal)
    (A : Config → Y) (A_cont : Continuous A) (θ : Config → Z) (θ_cont : Continuous θ)
    (J : X →L[ℂ] R) (compact : IsCompactOperator J)
    (estimate : ∀ b : B, ∃ C : NNReal, ∀ v, ‖v‖ ≤ C * (‖principal b v‖ + ‖J v‖))
    (lowerOrder : ∀ q : {q : Config × Config // π q.1 = π q.2}, ∃ T : R →L[ℂ] Y,
      D.right (A q.val.1) - D.left.flip (A q.val.2) = T.comp J)
    (ev : S → X →ₗ[ℂ] Matrix ι ι ℂ) (continuous_ev : ∀ s, Continuous (ev s)) (basePoint : S)
    (gauge : G → Xˣ) (embedding : Topology.IsEmbedding fun g => (gauge g).val)
    (rangeGauge : Set.range (fun g => (gauge g).val) = {v | ∀ s, (ev s v).det = 1})
    (dolbeault : ∀ g x, A (g • x) =
      D.right (D.left (gauge g).val (A x) - principal (π x) (gauge g).val) (↑(gauge g)⁻¹ : X))
    (higgs : ∀ g x, θ (g • x) =
      H.right (H.left (gauge g).val (θ x)) (↑(gauge g)⁻¹ : X))
    (stable : ∀ q v, transporterFamily D H π principal A θ q v = 0 →
      v ≠ 0 → (ev basePoint v).det ≠ 0) :
    ProperSMul G Config := by
  apply properSMul_of_determinant_one_transporters_over_base π π_cont invariant
    (transporterFamily D H π principal A θ)
    (continuous_transporterFamily D H π π_cont principal principal_cont A A_cont θ θ_cont)
    J compact _ ev continuous_ev basePoint (fun g => (gauge g).val) embedding rangeGauge _ stable
  · intro q
    obtain ⟨C,hC⟩ := estimate (π q.val.2)
    obtain ⟨T,hl⟩ := lowerOrder q
    exact transporterOperator_estimate D H (principal (π q.val.2)) (A q.val.2) (A q.val.1)
      (θ q.val.2) (θ q.val.1) J T hl hC
  · intro g x
    exact transporterOperator_apply_eq_zero_of_gauge D H (principal (π x)) (A x) (A (g • x))
      (θ x) (θ (g • x)) (gauge g) (dolbeault g x) (higgs g x)

end Properness

end NonlinearHodge.PaperGeometry.HitchinSlice
