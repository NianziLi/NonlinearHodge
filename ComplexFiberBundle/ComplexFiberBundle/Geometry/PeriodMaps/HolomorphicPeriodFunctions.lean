import ComplexFiberBundle.Geometry.PeriodMaps.PeriodFiberDifferential

open NonlinearHodge.PaperGeometry.PeriodCoordinates

namespace NzLean.VariationNonabelianHodgeStructure

variable {k : ℕ}
local notation "R" => (Fin k → ℝ)
local notation "Z" => (Fin k → ℂ)

/-- Lemma 6.14. On a fixed fiber the local period map Φ = (ξ, η)
and each of its scalar coordinates satisfy the Cauchy–Riemann equations
for J_A, before exponentiating the periods. -/
theorem lemma614 (Y : R ≃ₗ[ℝ] R) (X : R →ₗ[ℝ] R) (z v : Coordinates R) :
    let Φ := fun u => complexPeriodCoordinates (period Y X u)
    DifferentiableAt ℝ Φ z ∧
    fderiv ℝ Φ z (structureA Y v) = Complex.I • fderiv ℝ Φ z v ∧
    ∀ i : Fin k,
      fderiv ℝ (fun u => (Φ u).1 i) z (structureA Y v) =
        Complex.I * fderiv ℝ (fun u => (Φ u).1 i) z v ∧
      fderiv ℝ (fun u => (Φ u).2 i) z (structureA Y v) =
        Complex.I * fderiv ℝ (fun u => (Φ u).2 i) z v := by
  let P := (complexPeriodCoordinates.comp (periodLinearEquiv Y X).toLinearMap).toContinuousLinearMap
  have hp : P (structureA Y v) = Complex.I • P v := by
    change complexPeriodCoordinates (period Y X (structureA Y v)) = _
    rw [period_complex, complexPeriodCoordinates_structureB]
    rfl
  refine ⟨P.hasFDerivAt.differentiableAt, ?_, ?_⟩
  · change fderiv ℝ P z (structureA Y v) = Complex.I • fderiv ℝ P z v
    rw [P.hasFDerivAt.fderiv]
    exact hp
  intro i
  have coord (e : (Z × Z) →ₗ[ℂ] ℂ) :
      fderiv ℝ (fun u => e (P u)) z (structureA Y v) =
        Complex.I * fderiv ℝ (fun u => e (P u)) z v := by
    let L := e.toContinuousLinearMap.restrictScalars ℝ
    change fderiv ℝ (L ∘ P) z (structureA Y v) = Complex.I * fderiv ℝ (L ∘ P) z v
    rw [(L.hasFDerivAt.comp z P.hasFDerivAt).fderiv]
    change e (P (structureA Y v)) = Complex.I * e (P v)
    rw [hp, map_smul]
    rfl
  exact ⟨coord { toFun := fun w => w.1 i, map_add' := fun _ _ => rfl,
                 map_smul' := fun _ _ => rfl },
         coord { toFun := fun w => w.2 i, map_add' := fun _ _ => rfl,
                 map_smul' := fun _ _ => rfl }⟩

end NzLean.VariationNonabelianHodgeStructure
