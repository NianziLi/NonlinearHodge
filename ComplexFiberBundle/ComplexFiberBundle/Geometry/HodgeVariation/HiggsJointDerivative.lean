import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilyInFrames
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexRegularity
import Mathlib.Analysis.Complex.Conformal

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

set_option maxHeartbeats 2400000

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [FiniteDimensional ℂ Z]

/-- Differentiate in a parameter direction in a holomorphic ambient extension.
The restriction to the curve is still holomorphic. -/
theorem hol_partial_on_curve {n : ℕ} {f : ℂ × Coord n → Z} {z : ℂ} {p : Coord n}
    (hf : ∀ᶠ y in 𝓝 (z,p), DifferentiableAt ℂ f y) (v : ℂ × Coord n) :
    DifferentiableAt ℂ (fun y => fderiv ℂ f (y,p) v) z := by
  let X := ℂ × Coord n
  let x := (z,p)
  let _ : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  have hreg : ContDiffAt ℝ ∞ f x := contDiffAt_of_eventually_differentiableAt hf
  let D := fderiv ℝ (fderiv ℝ f) x
  have hD : HasFDerivAt (fderiv ℝ f) D x :=
    ((hreg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hv (u : X) : HasFDerivAt (fun y => fderiv ℝ f y u)
      ((ContinuousLinearMap.apply ℝ Z u).comp D) x :=
    (ContinuousLinearMap.apply ℝ Z u).hasFDerivAt.comp x hD
  have hs (a b : X) : D a b = D b a :=
    hreg.isSymmSndFDerivAt (by simp) a b
  have hI (u : X) : D (Complex.I • u) v = Complex.I • D u v := by
    have he : (fun y => fderiv ℝ f y (Complex.I • u)) =ᶠ[𝓝 x]
        (fun y => Complex.I • fderiv ℝ f y u) := by
      filter_upwards [hf] with y hy
      rw [(hy.hasFDerivAt.restrictScalars ℝ).fderiv]
      exact (fderiv ℂ f y).map_smul Complex.I u
    have hu := (hv (Complex.I • u)).unique
      (((hv u).const_smul Complex.I).congr_of_eventuallyEq he)
    rw [hs (Complex.I • u) v,hs u v]
    exact DFunLike.congr_fun hu v
  have hi : HasFDerivAt (fun w : ℂ => (w,p))
      (ContinuousLinearMap.inl ℝ ℂ (Coord n)) z :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const (𝕜 := ℝ) p z)
  have hd := (hv v).comp z hi
  have hc : DifferentiableAt ℂ (fun y => fderiv ℝ f (y,p) v) z := by
    apply HasFDerivAt.differentiableAt
    apply hd.complexOfReal_hasFDerivAt
    change D (Complex.I,0) v = Complex.I • D (1,0) v
    have he : Complex.I • ((1,0) : ℂ × Coord n) = (Complex.I,0) := by
      apply Prod.ext
      · exact mul_one _
      · exact smul_zero _
    have hh := hI (1,0)
    rw [he] at hh
    exact hh
  apply hc.congr_of_eventuallyEq
  filter_upwards [hi.continuousAt.eventually hf] with y hy
  rw [(hy.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

/-- In the reduced parameter case any differentiable parameter arc can be
used. Only its derivative at the central point is needed. -/
theorem jointAt_deriv_hol {Q : Parameter} {f : Loc Q → Z} {z : ℂ}
    {γ : ℂ → Q.Pts} {t : ℂ} (hf : jointAt (D := Q) f (z,γ t))
    (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t) :
    DifferentiableAt ℂ (fun y => deriv (fun s => f (y,γ s)) t) z := by
  obtain ⟨g,hg,he⟩ := hf
  let v := deriv (fun s => (γ s).val) t
  apply (hol_partial_on_curve hg (0,v)).congr_of_eventuallyEq
  have hc : ContinuousAt γ t :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hγ.continuousAt
  have ht : ContinuousAt (fun y : ℂ => (y,γ t)) z :=
    continuousAt_id.prodMk continuousAt_const
  have hp : ContinuousAt (fun y : ℂ => (y,(γ t).val)) z :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [ht.eventually he.eventually_nhds, hp.eventually hg] with y hy hd
  have ha : HasDerivAt (fun s => (y,(γ s).val)) (0,v) t :=
    (hasDerivAt_const t y).prodMk hγ.hasDerivAt
  have hs : ContinuousAt (fun s => (y,γ s)) t := continuousAt_const.prodMk hc
  apply HasDerivAt.deriv
  apply (hd.hasFDerivAt.comp_hasDerivAt t ha).congr_of_eventuallyEq
  exact hs.eventually hy

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
