import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodCoordinates
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic

/-! # Differentiation of rank-one period coordinates and Gauss–Manin lifts -/

noncomputable section

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The real period coordinates form an isomorphism of tangent models. -/
def periodLinearEquiv (Y : W ≃ₗ[ℝ] W) (X : W →ₗ[ℝ] W) :
    Coordinates W ≃ₗ[ℝ] Coordinates W where
  toFun := period Y X
  invFun := ofPeriod Y X
  left_inv := ofPeriod_period Y X
  right_inv := period_ofPeriod Y X
  map_add' a b := by
    rcases a with ⟨⟨a,b₀⟩,⟨c,d⟩⟩
    rcases b with ⟨⟨e,f⟩,⟨g,h⟩⟩
    simp [period, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  map_smul' r a := by
    rcases a with ⟨⟨a,b⟩,⟨c,d⟩⟩
    simp [period, smul_neg, smul_sub]

section FixedPeriod

variable [FiniteDimensional ℝ W] (Y : W ≃ₗ[ℝ] W) (X : W →ₗ[ℝ] W)

/-- The Fréchet derivative of the period map on a fixed fiber. -/
theorem hasFDerivAt_period (z : Coordinates W) :
    HasFDerivAt (period Y X) (periodLinearEquiv Y X).toLinearMap.toContinuousLinearMap z :=
  (periodLinearEquiv Y X).toLinearMap.toContinuousLinearMap.hasFDerivAt

/-- The derivative of the full period chart intertwines the fiber complex
structure with multiplication by i in the two period coordinates. -/
theorem fderiv_period_structureA (z v : Coordinates W) :
    fderiv ℝ (period Y X) z (structureA Y v) =
      structureB (fderiv ℝ (period Y X) z v) := by
  rw [(hasFDerivAt_period Y X z).fderiv]
  exact period_complex Y X v

end FixedPeriod

section MovingPeriod

variable [CompleteSpace W]
local notation "L" => W →L[ℝ] W

/-- Inverse period coordinates along a varying period matrix with fixed
periods. The imaginary part is required to be invertible at the evaluation
point, and totalized inversion agrees there with its actual inverse. -/
def horizontalCoordinates (X Y : L) (z : Coordinates W) : Coordinates W :=
  ((z.2.1 + X z.1.1, Y z.1.1), (-z.1.2, Ring.inverse Y (-(X z.1.2) - z.2.2)))

/-- Real base derivative of the horizontal lift keeping both periods fixed.
The final component differentiates the inverse imaginary period matrix. -/
theorem hasDerivAt_horizontalCoordinates {X Y : ℝ → L} {x : ℝ}
    {A B : L} (hX : HasDerivAt X A x) (hY : HasDerivAt Y B x)
    (y : Lˣ) (hy : Y x = y) (z : Coordinates W) :
    HasDerivAt (fun t => horizontalCoordinates (X t) (Y t) z)
      ((A z.1.1, B z.1.1), (0, (↑y⁻¹ : L) (-(A z.1.2) -
        B (horizontalCoordinates (X x) (Y x) z).2.2))) x := by
  have hinv := (hasFDerivAt_ringInverse (𝕜 := ℝ) y)
  rw [← hy] at hinv
  have hi := hinv.comp_hasDerivAt x hY
  have hA := hX.clm_apply (hasDerivAt_const x z.1.1)
  have hB := hY.clm_apply (hasDerivAt_const x z.1.1)
  have hp := hi.clm_apply (((hX.clm_apply (hasDerivAt_const x z.1.2)).neg).sub_const z.2.2)
  have h := ((hA.const_add z.2.1).prodMk hB).prodMk
    ((hasDerivAt_const x (-z.1.2)).prodMk hp)
  convert h using 1
  · rfl
  simp [horizontalCoordinates, hy, ContinuousLinearMap.mulLeftRight_apply,
    sub_eq_add_neg, add_comm, mul_assoc]

omit [CompleteSpace W] in
theorem horizontalCoordinates_eq_ofPeriod (X : L) (y : Lˣ) (z : Coordinates W) :
    horizontalCoordinates X y z =
      ofPeriod (ContinuousLinearEquiv.ofUnit y).toLinearEquiv X.toLinearMap z := by
  simp [horizontalCoordinates, ofPeriod, ContinuousLinearEquiv.ofUnit]

/-- Straight real paths in period-matrix space differentiate to the
specified real and imaginary variations of the matrix. -/
theorem horizontal_directional (X A B : L) (y : Lˣ) (z : Coordinates W) :
    deriv (fun t : ℝ => horizontalCoordinates (X + t • A) (↑y + t • B) z) 0 =
      ((A z.1.1, B z.1.1), (0, (↑y⁻¹ : L) (-(A z.1.2) -
        B (horizontalCoordinates X y z).2.2))) := by
  have line (P Q : L) : HasDerivAt (fun t : ℝ => P + t • Q) Q 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const Q).const_add P)
  simpa using (hasDerivAt_horizontalCoordinates (line X A) (line (y : L) B) y
    (by simp) z).deriv

/-- A scalar component of one complex coordinate. -/
def component (l : W →ₗ[ℝ] ℝ) (u : W × W) : ℂ := ⟨l u.1, l u.2⟩

/-- Holomorphic derivative along a real matrix variation and its imaginary
multiple, written in the underlying real coordinates. -/
def holVariation (a b : ℂ) : ℂ := (a - Complex.I * b) / 2

/-- All four complexified Gauss–Manin coefficients in (q,p) coordinates.
The two real velocities on the left are derivatives of the inverse period
coordinates at fixed (ξ,η). The arguments V include each symmetric basis
matrix Vᵢⱼ in the paper. -/
theorem gaussManin_coefficients (X V : L) (y : Lˣ) (z : Coordinates W)
    (l : W →ₗ[ℝ] ℝ) :
    let r := deriv (fun t : ℝ => horizontalCoordinates (X + t • V) (↑y + t • (0 : L)) z) 0
    let s := deriv (fun t : ℝ => horizontalCoordinates (X + t • (0 : L)) (↑y + t • V) z) 0
    let p := (horizontalCoordinates X y z).2
    let w := component l ((↑y⁻¹ : L) (V p.1), (↑y⁻¹ : L) (V p.2))
    holVariation (component l r.1) (component l s.1) = (l (V z.1.1) : ℂ) ∧
    holVariation (star (component l r.1)) (star (component l s.1)) = 0 ∧
    holVariation (component l r.2) (component l s.2) = Complex.I / 2 * w ∧
    holVariation (star (component l r.2)) (star (component l s.2)) = -(Complex.I / 2 * w) := by
  dsimp only
  rw [horizontal_directional, horizontal_directional]
  simp only [zero_apply, map_zero, neg_zero, sub_zero, zero_sub,
    map_neg, horizontalCoordinates, component, holVariation]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply Complex.ext <;> simp [Complex.div_ofNat_re, Complex.div_ofNat_im] <;> ring

end MovingPeriod
end NonlinearHodge.PaperGeometry.PeriodCoordinates
