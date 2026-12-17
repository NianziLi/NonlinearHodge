import ComplexFiberBundle.Geometry.HodgeVariation.IntrinsicJointTwist
noncomputable section
namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
universe u v
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {x : D.total.carrier}
  {T : ComplexManifold.{v}} {J : HiggsMorphisms.Object T}
  {y : J.total.carrier}


/-- The derivative of a holomorphic base change and its vertical
restriction. The base derivative is arbitrary, including zero. -/
structure VerticalChange (D : HiggsMorphisms.Object S) (x : D.total.carrier)
    (J : HiggsMorphisms.Object T) (y : J.total.carrier) where
  base : S.model →ₗ[ℂ] T.model
  total : D.total.model →ₗ[ℂ] J.total.model
  vert : NativeVertical D x ≃ₗ[ℂ] NativeVertical J y
  vertical : ∀ v, total v.val = (vert v).val
  over : ∀ w : D.total.model,
    TangentSequence.projection (E := J.total.model) (B := T.model) J.projection y (total w) =
      base (TangentSequence.projection (E := D.total.model) (B := S.model) D.projection x w)

namespace VerticalChange

variable (φ : VerticalChange D x J y)

def displacement (σ : NativeLift D x) (τ : NativeLift J y) :
    S.model →ₗ[ℝ] NativeVertical J y := by
  let a : T.model →ₗ[ℝ] J.total.model := τ.val
  let b : S.model →ₗ[ℝ] D.total.model := σ.val
  let d : S.model →ₗ[ℝ] J.total.model :=
    (a.comp (φ.base.restrictScalars ℝ)) - (φ.total.restrictScalars ℝ).comp b
  let d' : S.model →ₗ[ℝ] TangentSpace (modelWithCornersSelf ℂ J.total.model) y := d
  refine d'.codRestrict ((NativeVertical J y).restrictScalars ℝ) ?_
  intro μ
  change TangentSequence.projection (E := J.total.model) (B := T.model) J.projection y
    (τ.val (φ.base μ) - (show TangentSpace (modelWithCornersSelf ℂ J.total.model) y from φ.total (σ.val μ))) = 0
  erw [map_sub,φ.over,τ.property,σ.property,sub_self]

/-- Correct any reference lift by precisely the vertical discrepancy.
Its value will be independent of the reference. -/
def lift (σ : NativeLift D x) (τ : NativeLift J y) : NativeLift D x :=
  Splittings.translate σ ((φ.vert.symm.restrictScalars ℝ).toLinearMap.comp
    (φ.displacement σ τ))

theorem lift_eq (σ : NativeLift D x) (τ : NativeLift J y) (μ : S.model) :
    φ.total ((φ.lift σ τ).val μ) = τ.val (φ.base μ) := by
  change φ.total ((φ.vert.symm (φ.displacement σ τ μ)).val + σ.val μ) = _
  erw [map_add,φ.vertical,LinearEquiv.apply_symm_apply]
  exact sub_add_cancel _ _

theorem lift_unique (σ σ' : NativeLift D x) (τ : NativeLift J y)
    (hs : ∀ μ : S.model, φ.total (σ'.val μ) = τ.val (φ.base μ)) :
    σ' = φ.lift σ τ := by
  apply Subtype.ext
  apply LinearMap.ext
  intro μ
  have hv : φ.vert (Splittings.difference (φ.lift σ τ) σ' μ) = 0 := by
    apply Subtype.ext
    erw [← φ.vertical]
    change φ.total (σ'.val μ - (φ.lift σ τ).val μ) = 0
    erw [map_sub,hs,φ.lift_eq,sub_self]
  exact sub_eq_zero.mp (congrArg Subtype.val
    (φ.vert.injective (hv.trans (map_zero φ.vert).symm)))

theorem difference (σ : NativeLift D x) (τ ρ : NativeLift J y) (μ : S.model) :
    φ.vert (Splittings.difference (φ.lift σ τ) (φ.lift σ ρ) μ) =
      Splittings.difference τ ρ (φ.base μ) := by
  apply Subtype.ext
  erw [← φ.vertical]
  change φ.total ((φ.lift σ ρ).val μ - (φ.lift σ τ).val μ) = _
  erw [map_sub,φ.lift_eq,φ.lift_eq]
  rfl

theorem holPart (σ : NativeLift D x) (τ : NativeLift J y) :
    nativeHolPart D x (φ.lift σ τ) = φ.lift σ (nativeHolPart J y τ) := by
  apply φ.lift_unique
  intro μ
  change φ.total ((2:ℂ)⁻¹ • ((φ.lift σ τ).val μ -
    Complex.I • (φ.lift σ τ).val (Complex.I • μ))) =
    (2:ℂ)⁻¹ • (τ.val (φ.base μ) - Complex.I • τ.val (Complex.I • φ.base μ))
  erw [map_smul,map_sub,map_smul,φ.lift_eq,φ.lift_eq,map_smul]
  rfl

end VerticalChange
end NonlinearHodge.PaperGeometry.SemisimpleEnergy
end
