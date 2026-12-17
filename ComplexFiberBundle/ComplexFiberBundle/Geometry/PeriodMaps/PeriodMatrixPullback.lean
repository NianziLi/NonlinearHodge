import ComplexFiberBundle.Geometry.PeriodMaps.PeriodFamilySmooth
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodPullbackGM

/-! # Reconstruction for a holomorphic matrix-valued period map -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

variable {k : ℕ}
abbrev MarkedPeriodMatrix (k : ℕ) := Fin k → Fin k → ℂ

/-- The real matrix acting on finite period vectors obtained from the real
or imaginary coefficient map on the entries of a complex period matrix. -/
def matrixCoefficientPart (l : ℂ →L[ℝ] ℝ) : MarkedPeriodMatrix k →ₗ[ℝ] FamilyEnd k where
  toFun M := ContinuousLinearMap.pi fun i =>
    ∑ j : Fin k, l (M i j) • (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ)
  map_add' M N := by
    ext v i
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' r M := by
    ext v i
    have scale (z : ℂ) : l ((r : ℂ) * z) = r * l z := by
      simpa [Complex.real_smul] using l.map_smul r z
    simp [smul_smul, Finset.mul_sum, mul_assoc, scale]

/-- Splitting an actual complex period matrix into its two real operators. -/
def periodMatrixParts : MarkedPeriodMatrix k →L[ℝ] FamilyEnd k × FamilyEnd k := by
  letI : FiniteDimensional ℝ ℂ := FiniteDimensional.of_injective
    Complex.equivRealProdCLM.toLinearMap Complex.equivRealProdCLM.injective
  exact (matrixCoefficientPart Complex.reCLM).toContinuousLinearMap.prod
    (matrixCoefficientPart Complex.imCLM).toContinuousLinearMap

theorem periodMatrixParts_I (M : MarkedPeriodMatrix k) :
    periodMatrixParts (Complex.I • M) = (-(periodMatrixParts M).2, (periodMatrixParts M).1) := by
  apply Prod.ext <;> ext v i <;>
    simp [periodMatrixParts, matrixCoefficientPart, Complex.mul_re, Complex.mul_im,
      ← Finset.sum_neg_distrib]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Holomorphicity in the native complex matrix model supplies both the
real Fréchet derivative and its Cauchy–Riemann identity used in the
pullback theorems. -/
theorem periodMatrix_differential (π : E → MarkedPeriodMatrix k) (b : E)
    (hπ : DifferentiableAt ℂ π b) :
    let d := periodMatrixParts.comp ((fderiv ℂ π b).restrictScalars ℝ)
    HasFDerivAt (fun b => periodMatrixParts (π b)) d b ∧
      ∀ u, d (Complex.I • u) = (-(d u).2, (d u).1) := by
  refine ⟨periodMatrixParts.hasFDerivAt.comp b (hπ.hasFDerivAt.restrictScalars ℝ), ?_⟩
  intro u
  change periodMatrixParts ((fderiv ℂ π b) (Complex.I • u)) = _
  rw [map_smul, periodMatrixParts_I]
  rfl

/-- Invert the real fiber Hessian block at fixed period matrix. -/
private def solveFiberMetric (X : FamilyEnd k) (Y : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ))
    (v : (Fin k → ℝ) × (Fin k → ℝ)) :=
  let a := Y.symm (v.1 - X v.2)
  (a, Y v.2 - X a)

private theorem fiberMetric_solve (X : FamilyEnd k) (Y : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ))
    (v : (Fin k → ℝ) × (Fin k → ℝ)) :
    fiberMetricBlock X Y (solveFiberMetric X Y v) = v := by
  rcases v with ⟨r,i⟩
  simp [solveFiberMetric, fiberMetricBlock]

/-- The two components of the vertical correction are obtained by applying
the inverse fiber Hessian to the mixed derivatives of the pulled-back
potential in the directions i u and u. -/
def pulledSymplecticCorrection (π : E → MarkedPeriodMatrix k) (b u : E)
    (Y : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)) (s t : Fin k → ℝ) : Coordinates (Fin k → ℝ) :=
  let P := fun x => periodMatrixParts (π x)
  let G := fun x => gradientBlock (P x).1 (P x).2 s t
  let r := solveFiberMetric (P b).1 Y (-fderiv ℝ G b (Complex.I • u))
  let i := solveFiberMetric (P b).1 Y (-fderiv ℝ G b u)
  ((r.1,i.1),(r.2,i.2))

/-- Rank-one reconstruction in any marked holomorphic period family. The
symplectic correction is constructed, and complex linearity of the period
derivative follows from holomorphicity. -/
theorem holomorphicFamily_reconstruction (π : E → MarkedPeriodMatrix k) (b u : E)
    (hπ : DifferentiableAt ℂ π b)
    (Y : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)) (hy : (periodMatrixParts (π b)).2 = Y.toContinuousLinearMap)
    (s t : Fin k → ℝ) :
    let X := (periodMatrixParts (π b)).1
    let d := periodMatrixParts ((fderiv ℂ π b) u)
    (-ofPeriod Y.toLinearEquiv X.toLinearMap (pulledSymplecticCorrection π b u Y s t)) =
      (2 * Real.sqrt 2) • inversePeriodTwist Y (pulledHiggs d.1 d.2 (-s, -Y.symm (t + X s))) := by
  let P := fun x => periodMatrixParts (π x)
  let D := periodMatrixParts.comp ((fderiv ℂ π b).restrictScalars ℝ)
  have h := periodMatrix_differential π b hπ
  apply reconstruction_along_periodMap P b u D h.1 (h.2 u) Y hy s t
  · exact fiberMetric_solve _ _ _
  · exact fiberMetric_solve _ _ _

/-- In the same holomorphic period family, the first twisted identity is
read off from the genuine directional derivatives of the flat lift. -/
theorem holomorphicFamily_conjugateHiggs (π : E → MarkedPeriodMatrix k) (b u : E)
    (hπ : DifferentiableAt ℂ π b) (y : (FamilyEnd k)ˣ)
    (hy : (periodMatrixParts (π b)).2 = y) (z : Coordinates (Fin k → ℝ))
    (l : (Fin k → ℝ) →ₗ[ℝ] ℝ) :
    let P := fun x => periodMatrixParts (π x)
    let d := periodMatrixParts ((fderiv ℂ π b) u)
    let H := fun v : E => deriv (fun r : ℝ =>
      horizontalCoordinates (P (b + r • v)).1 (P (b + r • v)).2 z) 0
    let p := (horizontalCoordinates (P b).1 (P b).2 z).2
    holVariation (star (component l (H u).1)) (star (component l (H (Complex.I • u)).1)) = 0 ∧
    component l (structureB (structureA (ContinuousLinearEquiv.ofUnit y).toLinearEquiv
      (pulledHiggs d.1 d.2 p))).2 =
      star (holVariation (star (component l (H u).2)) (star (component l (H (Complex.I • u)).2))) := by
  have h := periodMatrix_differential π b hπ
  exact conjugateHiggs_along_periodMap _ b u _ h.1 (h.2 u) y hy z l

end NonlinearHodge.PaperGeometry.PeriodCoordinates
