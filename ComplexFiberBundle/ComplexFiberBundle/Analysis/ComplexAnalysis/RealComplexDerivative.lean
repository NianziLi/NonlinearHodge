import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.Star

/-! # Holomorphic comparison from the real chart derivative -/

noncomputable section
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℂ E] [NormedSpace ℂ F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F]

/-- Complex scalar multiplication expressed using the real and imaginary parts. -/
theorem complex_smul_split (c : ℂ) (u : E) :
    c • u = c.re • u + c.im • (Complex.I • u) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c.re u,
    RCLike.real_smul_eq_coe_smul (K := ℂ) c.im (Complex.I • u),
    smul_smul, ← add_smul]
  exact congrArg (fun z : ℂ => z • u) (Complex.re_add_im c).symm

/-- A real derivative intertwining the two complex structures gives the
complex derivative, with the same underlying map. -/
theorem differentiableAt_complex_of_real {f : E → F} {x : E}
    (hd : DifferentiableAt ℝ f x)
    (linear : ∀ v, fderiv ℝ f x (Complex.I • v) = Complex.I • fderiv ℝ f x v) :
    DifferentiableAt ℂ f x := by
  let R := fderiv ℝ f x
  let L : E →L[ℂ] F :=
    { toLinearMap :=
        { toFun := R
          map_add' := map_add R
          map_smul' := fun c v => by
            change R (c • v) = c • R v
            rw [complex_smul_split c v, complex_smul_split c (R v), map_add, map_smul, map_smul]
            exact congrArg (fun w => c.re • R v + c.im • w) (linear v) }
      cont := R.continuous }
  refine ⟨L,?_⟩
  have remainder := (hasFDerivAt_iff_isLittleO_nhds_zero (𝕜 := ℝ)).mp hd.hasFDerivAt
  exact hasFDerivAt_iff_isLittleO_nhds_zero.mpr remainder

/-- An antiholomorphic expression in ambient coordinates gives an
antilinear derivative in local manifold coordinates, provided the
target coordinate embedding has injective differential. -/
theorem fderiv_anticommutes_of_star_comp
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [StarAddMonoid W] [ContinuousStar W]
    [StarModule ℝ W] [StarModule ℂ W]
    {f : E → F} {embed : F → W} {h : E → W} {x : E}
    (hf : DifferentiableAt ℝ f x) (hemb : DifferentiableAt ℂ embed (f x))
    (injective : Function.Injective (fderiv ℂ embed (f x)))
    (hh : DifferentiableAt ℂ h x)
    (eq : embed ∘ f =ᶠ[𝓝 x] star ∘ h) :
    ∀ v, fderiv ℝ f x (Complex.I • v) = -(Complex.I • fderiv ℝ f x v) := by
  let A := fderiv ℂ embed (f x)
  let B := fderiv ℂ h x
  let adj := (starL' ℝ (A := W)).toContinuousLinearMap
  have d₁ := (hemb.hasFDerivAt.restrictScalars ℝ).comp x hf.hasFDerivAt
  have d₂ := adj.hasFDerivAt.comp x (hh.hasFDerivAt.restrictScalars ℝ)
  have same := d₁.unique (d₂.congr_of_eventuallyEq eq)
  have image (v : E) : A (fderiv ℝ f x v) = star (B v) := DFunLike.congr_fun same v
  intro v
  apply injective
  change A (fderiv ℝ f x (Complex.I • v)) = A (-(Complex.I • fderiv ℝ f x v))
  rw [image (Complex.I • v),map_neg A,map_smul A,image v,map_smul B,
    star_smul,Complex.star_def,Complex.conj_I,neg_smul]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace E X] [ChartedSpace F Y]

/-- In complex manifold charts, a continuous comparison with a real
derivative preserving complex multiplication is holomorphic at the point.
This applies to the identity between two realizations of a Dolbeault
operator once the underlying complex structures have been identified. -/
theorem mdifferentiableAt_of_complex_realChartDerivative {f : X → Y} {x : X}
    (continuous : ContinuousAt f x)
    (diff : DifferentiableAt ℝ (writtenInExtChartAt 𝓘(ℂ,E) 𝓘(ℂ,F) x f)
      (extChartAt 𝓘(ℂ,E) x x))
    (linear : ∀ v, fderiv ℝ (writtenInExtChartAt 𝓘(ℂ,E) 𝓘(ℂ,F) x f)
      (extChartAt 𝓘(ℂ,E) x x) (Complex.I • v) =
        Complex.I • fderiv ℝ (writtenInExtChartAt 𝓘(ℂ,E) 𝓘(ℂ,F) x f)
          (extChartAt 𝓘(ℂ,E) x x) v) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x := by
  rw [mdifferentiableAt_iff]
  exact ⟨continuous,(differentiableAt_complex_of_real diff linear).differentiableWithinAt⟩

/-- The Cauchy–Riemann condition in an arbitrary pair of complex charts
gives the actual manifold differential. The anti-linear part is written
without its inessential factor of one half. -/
theorem mdifferentiableAt_of_zero_antilinearChartDerivative {f : X → Y} {x : X}
    (continuous : ContinuousAt f x)
    (diff : DifferentiableAt ℝ (writtenInExtChartAt 𝓘(ℂ,E) 𝓘(ℂ,F) x f)
      (extChartAt 𝓘(ℂ,E) x x))
    (antilinear :
      let d := fderiv ℝ (writtenInExtChartAt 𝓘(ℂ,E) 𝓘(ℂ,F) x f) (extChartAt 𝓘(ℂ,E) x x)
      ∀ v, d v + Complex.I • d (Complex.I • v) = 0) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x := by
  apply mdifferentiableAt_of_complex_realChartDerivative continuous diff
  intro v
  have h := congrArg (Complex.I • ·) (antilinear v)
  simp only [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_zero] at h
  exact (sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)).symm

/-- A common real coordinate system compares two complex charts. If both
chart differentials take the same complex structure to multiplication by
`I`, the comparison is holomorphic. -/
theorem mdifferentiableAt_of_common_real_coordinates
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : X → Y} {x : X} (hf : ContinuousAt f x)
    (κ : E → W) (coordY : W → F)
    (A : W ≃L[ℝ] E) (B : W →L[ℝ] F) (J : W → W)
    (hκ : HasFDerivAt κ A.symm.toContinuousLinearMap (extChartAt 𝓘(ℂ,E) x x))
    (hcoordY : HasFDerivAt coordY B (κ (extChartAt 𝓘(ℂ,E) x x)))
    (chart : writtenInExtChartAt 𝓘(ℂ,E) 𝓘(ℂ,F) x f =ᶠ[𝓝 (extChartAt 𝓘(ℂ,E) x x)] coordY ∘ κ)
    (hA : ∀ w, A (J w) = Complex.I • A w)
    (hB : ∀ w, B (J w) = Complex.I • B w) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x := by
  let e := extChartAt 𝓘(ℂ,E) x x
  have deriv : HasFDerivAt (writtenInExtChartAt 𝓘(ℂ,E) 𝓘(ℂ,F) x f)
      (B.comp A.symm.toContinuousLinearMap) e :=
    (hcoordY.comp e hκ).congr_of_eventuallyEq chart
  apply mdifferentiableAt_of_complex_realChartDerivative hf deriv.differentiableAt
  intro v
  rw [deriv.fderiv]
  have j : A.symm (Complex.I • v) = J (A.symm v) := by
    apply A.injective
    rw [hA,A.apply_symm_apply,A.apply_symm_apply]
  change B (A.symm (Complex.I • v)) = Complex.I • B (A.symm v)
  rw [j,hB]

end NonlinearHodge.PaperGeometry
