import NonlinearBKNMorphism.Geometry.Subbundles.TautologicalPlot

/-!
# Rescaling a local representative of a line

The transformation formula follows by pairing the residual of the
orthogonal projection with the nonzero representative.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.Connection

open Subbundles Subbundles.Projective537 Coupling.Global

variable {B E : Type} {S ι Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace S] [ChartedSpace B S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : Atlas B S E ι}
    (L : A.Connection) {i j : ι} {x : Y} {u : Y → S}

set_option maxHeartbeats 500000

variable {r : Y → E} {f : Y → ℂ}

theorem onPlotLine_inner (hr : r x ≠ 0) (w : Y) :
    ⟪r x, fderiv ℝ r x w + L.inPlot i u x w (r x)⟫_ℂ =
      L.onPlotLine i u r x ![w] * ⟪r x,r x⟫_ℂ := by
  have he := projected_residual (fun z =>
    ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).comp (L.inPlot i u z)).flip)
    r hr ![w]
  rw [inner_sub_right,inner_smul_right] at he
  exact sub_eq_zero.mp he

theorem onPlotLine_smul (hr : r x ≠ 0) (hf : f x ≠ 0)
    (dr : DifferentiableAt ℝ r x) (df : DifferentiableAt ℝ f x) (w : Y) :
    L.onPlotLine i u (f • r) x ![w] * f x =
      f x * L.onPlotLine i u r x ![w] + fderiv ℝ f x w := by
  have hn : (f • r) x ≠ 0 := smul_ne_zero hf hr
  have h := L.onPlotLine_inner (i := i) (u := u) (r := f • r) hn w
  rw [fderiv_smul df dr,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,show (f • r) x = f x • r x from rfl,map_smul,add_right_comm,← smul_add,
    inner_smul_left,inner_add_right,inner_smul_right,inner_smul_right,
    L.onPlotLine_inner hr w,inner_smul_left,inner_smul_right] at h
  apply mul_right_cancel₀ (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hf)
    (inner_self_ne_zero (𝕜 := ℂ) |>.mpr hr))
  linear_combination -h

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.Connection
