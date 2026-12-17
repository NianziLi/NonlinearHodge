import ComplexFiberBundle.Geometry.PeriodMaps.PeriodQuotientManifold

/-! # The fiber complex structure in the actual rank-one quotient chart -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

variable {k : ℕ}
local notation "R" => (Fin k → ℝ)
local notation "Z" => (Fin k → ℂ)

/-- Combining the real components of the two periods is real linear. -/
def complexPeriodCoordinates : Coordinates R →ₗ[ℝ] Z × Z where
  toFun z := (complexCoordinate z.1, complexCoordinate z.2)
  map_add' a b := by ext i <;> rfl
  map_smul' r a := by ext i <;> apply Complex.ext <;> simp [complexCoordinate, Complex.real_smul, Complex.mul_re, Complex.mul_im]

theorem complexPeriodCoordinates_structureB (z : Coordinates R) :
    complexPeriodCoordinates (structureB z) = Complex.I • complexPeriodCoordinates z := by
  ext i <;> apply Complex.ext <;> simp [complexPeriodCoordinates, structureB, complexCoordinate, Complex.mul_re, Complex.mul_im]

/-- In exponentiated quotient coordinates the derivative of the projection
ρ from actual (q,p)-representatives carries J_A to multiplication by i. -/
theorem quotientProjection_structureA (Y : R ≃ₗ[ℝ] R) (X : R →ₗ[ℝ] R)
    (z v : Coordinates R) :
    let ρ := fun u => quotientChart Y X (Quotient.mk _ u)
    fderiv ℝ ρ z (structureA Y v) = Complex.I • fderiv ℝ ρ z v := by
  let P := (complexPeriodCoordinates.comp (periodLinearEquiv Y X).toLinearMap).toContinuousLinearMap
  let g := logToQuotientChart (P z)
  have h : DifferentiableAt ℂ g (P z) :=
    ((logToQuotientChart_biholomorphic (P z)).1 _ (logToQuotientChart_center _)).differentiableAt
      (g.open_source.mem_nhds (logToQuotientChart_center _))
  have hp : P (structureA Y v) = Complex.I • P v := by
    change complexPeriodCoordinates (period Y X (structureA Y v)) = _
    rw [period_complex, complexPeriodCoordinates_structureB]
    rfl
  have hg := (h.hasFDerivAt.restrictScalars ℝ).comp z P.hasFDerivAt
  change fderiv ℝ (g ∘ P) z (structureA Y v) = Complex.I • fderiv ℝ (g ∘ P) z v
  rw [hg.fderiv]
  change fderiv ℂ g (P z) (P (structureA Y v)) = Complex.I • fderiv ℂ g (P z) (P v)
  rw [hp, map_smul]

end NonlinearHodge.PaperGeometry.PeriodCoordinates
