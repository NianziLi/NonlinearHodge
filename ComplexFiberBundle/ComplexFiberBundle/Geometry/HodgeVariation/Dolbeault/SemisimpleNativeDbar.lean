import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleAtlasReconstruction
import ComplexFiberBundle.Analysis.ComplexAnalysis.RealComplexDerivative

/-! # Intrinsic complex-linear part of a real Gauss–Manin splitting

The holomorphic projection is taken on the tangent sequence itself.
In an adapted chart this projects only the vertical coefficient, since
the identity on the base is already complex-linear.
-/

noncomputable section

open scoped Manifold

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

section Linear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]

/-- The real-linear map underlying the complex-linear part. -/
def holomorphicPartLinear (L : E →ₗ[ℝ] F) : E →ₗ[ℝ] F :=
  ((2 : ℂ)⁻¹ • (LinearMap.id : F →ₗ[ℝ] F)).comp
    (L - (Complex.I • (LinearMap.id : F →ₗ[ℝ] F)).comp
      (L.comp (Complex.I • (LinearMap.id : E →ₗ[ℝ] E))))

theorem holomorphicPartLinear_apply (L : E →ₗ[ℝ] F) (v : E) :
    holomorphicPartLinear L v = holomorphicPart L v := rfl

theorem holomorphicPartLinear_smul (L : E →ₗ[ℝ] F) (c : ℂ) (v : E) :
    holomorphicPartLinear L (c • v) = c • holomorphicPartLinear L v := by
  have hI : holomorphicPartLinear L (Complex.I • v) =
      Complex.I • holomorphicPartLinear L v := by
    rw [holomorphicPartLinear_apply, holomorphicPartLinear_apply]
    unfold holomorphicPart
    rw [smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul, map_neg, smul_neg,
      sub_neg_eq_add, smul_comm Complex.I (2 : ℂ)⁻¹, smul_sub, smul_smul Complex.I Complex.I,
      Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
  rw [complex_smul_split c v, complex_smul_split c (holomorphicPartLinear L v),
    map_add, map_smul, map_smul, hI]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem half_identity (v : E) :
    (2 : ℂ)⁻¹ • (v - Complex.I • (Complex.I • v)) = v := by
  rw [smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
    ← two_smul ℂ v, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

end Linear

universe u
variable {S : ComplexManifold.{u}} (D : HiggsMorphisms.Object S) (x : D.total.carrier)

local notation "πD" => TangentSequence.projection (E := D.total.model) (B := S.model) D.projection x
local notation "RealLift" => Splittings.Splitting (LinearMap.restrictScalars ℝ πD)

/-- Intrinsic projection to complex-linear horizontal lifts. -/
def nativeHolPart (L : RealLift) : RealLift := by
  refine ⟨holomorphicPartLinear (E := S.model) (F := D.total.model) L.val, ?_⟩
  intro μ
  change πD ((2 : ℂ)⁻¹ • (L.val μ - Complex.I • L.val (Complex.I • μ))) = μ
  have proj : ∀ v, πD (L.val v) = v := L.property
  rw [map_smul, map_sub, map_smul, proj, proj]
  exact half_identity (E := S.model) μ

/-- The projected real splitting is a splitting over the complex numbers. -/
def nativeComplexLift (L : RealLift) :
    TangentSequence.HorizontalLift (E := D.total.model) (B := S.model) D.projection x :=
  ⟨{ toFun := (nativeHolPart D x L).val
     map_add' := map_add (nativeHolPart D x L).val
     map_smul' := holomorphicPartLinear_smul (E := S.model) (F := D.total.model) L.val }, (nativeHolPart D x L).property⟩

variable {D x}
  {W V H K Z : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  [AddCommGroup Z] [Module ℂ Z]
  (a : TangentSequence.AdaptedChart (E := D.total.model) (B := S.model) D.projection W)
  (hx : x ∈ a.chart.source)

/-- A change to adapted coordinates commutes with the intrinsic projection. -/
theorem nativeHolPart_realLift (L : S.model →ₗ[ℝ] W) :
    nativeHolPart D x (realLift a hx L) = realLift a hx (holomorphicPartLinear L) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro μ
  let e := a.tangentFrame hx
  change (2 : ℂ)⁻¹ • (e.symm (L μ, μ) - Complex.I • e.symm (L (Complex.I • μ), Complex.I • μ)) =
    e.symm (holomorphicPart L μ, μ)
  rw [← map_smul, ← map_sub, ← map_smul]
  apply congrArg e.symm
  apply Prod.ext
  · rfl
  · exact half_identity (E := S.model) μ

variable {energy : S.model × V → ℝ} {q : S.model → H × K → W}
  {transition : S.model → W → V} {field : S.model → S.model → W → W}
  {y : H × K}
  (c : SmoothChartAt energy q transition field Z
    (chartAt S.model (D.projection x) (D.projection x)) y)

/-- The difference from the complex-linear part is the intrinsic
antiholomorphic Gauss–Manin correction. -/
theorem native_dbar_lift_difference (μ : S.model)
    (hθ : reconstructionFrame a hx c.comparison (verticalHiggs D x μ) = c.higgsTangent μ) :
    let e := reconstructionFrame a hx c.comparison
    let A := transportEnd e c.A.toLinearMap
    let s := chartAt S.model (D.projection x) (D.projection x)
    let L := flatCoefficient transition s (q s y) c.comparison
    let gm := realLift a hx L
    Splittings.difference (nativeHolPart D x gm) gm μ = Complex.I • A (verticalHiggs D x μ) := by
  dsimp only
  rw [nativeHolPart_realLift]
  exact dbar_lift_difference a hx c μ hθ

/-- Recover the Higgs field from the native correction by applying
the inverse of the product of the two vertical complex structures. -/
theorem native_dbar_recover (μ : S.model)
    (hθ : reconstructionFrame a hx c.comparison (verticalHiggs D x μ) = c.higgsTangent μ) :
    let e := reconstructionFrame a hx c.comparison
    let A := transportEnd e c.A.toLinearMap
    let s := chartAt S.model (D.projection x) (D.projection x)
    let L := flatCoefficient transition s (q s y) c.comparison
    let gm := realLift a hx L
    verticalHiggs D x μ = -(Complex.I • A (Splittings.difference (nativeHolPart D x gm) gm μ)) := by
  intro e A s L gm
  have hd : Splittings.difference (nativeHolPart D x gm) gm μ =
      Complex.I • A (verticalHiggs D x μ) := native_dbar_lift_difference a hx c μ hθ
  rw [hd, ← transport_B a hx c, ← transport_B a hx c]
  apply e.injective
  unfold A
  rw [map_neg, transportEnd_map, transportEnd_map, transportEnd_map, transportEnd_map, hθ]
  change c.higgsTangent μ = -(c.B (c.A (c.B (c.A (c.higgsTangent μ)))))
  rw [← c.dbar_eq]
  exact c.reconstruction.recover_from_dbar μ

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
