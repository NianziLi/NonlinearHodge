import ComplexFiberBundle.Geometry.HodgeVariation.RawHiggsPatch

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw.Patch

private theorem chart_left_inverse {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (c : OpenPartialHomeomorph X Y) (hc : ContDiffOn ℝ ∞ c c.source)
    (hi : ContDiffOn ℝ ∞ c.symm c.target) (p : X) (hp : p ∈ c.source) :
    Function.LeftInverse (fderiv ℝ c.symm (c p)) (fderiv ℝ c p) := by
  have h₁ := (hc.contDiffAt (c.open_source.mem_nhds hp)).differentiableAt (by simp)
  have h₂ := (hi.contDiffAt (c.open_target.mem_nhds (c.map_source hp))).differentiableAt
    (by simp)
  have d := h₂.hasFDerivAt.comp p h₁.hasFDerivAt
  have e := d.unique ((hasFDerivAt_id (𝕜 := ℝ) p).congr_of_eventuallyEq (by
    filter_upwards [c.open_source.eventually_mem hp] with q hq
    exact c.left_inv hq))
  exact fun w => DFunLike.congr_fun e w

variable {B F E Z : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (C : Patch B F E Z) (p : B × E) (hp : p ∈ C.c.source)

include hp

theorem deriv_injective : Function.Injective (fderiv ℝ C.c p) :=
  (chart_left_inverse C.c C.smooth C.inverseSmooth p hp).injective

/-- The first component of the differential of a submersion chart
is exactly the base component of the tangent vector. -/
theorem fst_deriv (w : B × E) : (fderiv ℝ C.c p w).1 = w.1 := by
  have hd := (C.smooth.contDiffAt (C.c.open_source.mem_nhds hp)).differentiableAt (by simp)
  have d := (ContinuousLinearMap.fst ℝ B F).hasFDerivAt.comp p hd.hasFDerivAt
  have e := d.unique ((ContinuousLinearMap.fst ℝ B E).hasFDerivAt.congr_of_eventuallyEq (by
    filter_upwards [C.c.open_source.eventually_mem hp] with q hq
    exact C.first q hq))
  exact DFunLike.congr_fun e w

/-- In the adapted coordinates the pulled-back complex structure
acts by multiplication by i. -/
theorem coord_I (w : B × E) :
    fderiv ℝ C.c p (C.I p w) = Complex.I • fderiv ℝ C.c p w := by
  have hr := chart_left_inverse C.c.symm C.inverseSmooth C.smooth (C.c p)
    (C.c.map_source hp)
  rw [OpenPartialHomeomorph.symm_symm,C.c.left_inv hp] at hr
  rw [C.I_apply]
  exact hr _

/-- The first component of the complex structure is fixed by the base.
The two remaining blocks are obtained by restricting its second component
to the horizontal and vertical summands of the product chart. -/
theorem block_I (w : B × E) :
    C.I p w = (Complex.I • w.1,C.K p w.1 + C.J p w.2) := by
  apply Prod.ext
  · rw [← C.fst_deriv p hp (C.I p w),C.coord_I p hp]
    exact congrArg (fun b : B => Complex.I • b) (C.fst_deriv p hp w)
  · change (C.I p w).2 = (C.I p (w.1,0)).2 + (C.I p (0,w.2)).2
    have he : (w.1,(0 : E)) + ((0 : B),w.2) = w := by simp
    exact congrArg Prod.snd ((congrArg (C.I p) he.symm).trans (map_add (C.I p) _ _))

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw.Patch
