import ComplexFiberBundle.Geometry.GaugeTheory.HitchinPullbackCurvature
import ComplexFiberBundle.Geometry.GaugeTheory.HitchinRadialTransport

/-! # Local parallel frames from zero matrix curvature -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- On a convex flat coordinate region, direct radial transport agrees
with transport along the other two sides of a triangle. -/
theorem radialTransport_triangle_of_flat (connection : C(E,E →L[ℝ] A))
    (smooth : ContDiff ℝ 1 connection) {U : Set E} (convex : Convex ℝ U)
    (flat : ∀ x ∈ U, ∀ v w, matrixCurvature connection x v w = 0)
    {o x y : E} (ho : o ∈ U) (hx : x ∈ U) (hy : y ∈ U) :
    radialTransport connection o (y - o) =
      radialTransport connection x (y - x) * radialTransport connection o (x - o) := by
  let H (p : ℝ × ℝ) := o + p.2 • ((x - o) + p.1 • (y - x))
  have hH : ContDiff ℝ 2 H :=
    contDiff_const.add (contDiff_snd.smul (contDiff_const.add (contDiff_fst.smul contDiff_const)))
  have first (s t : ℝ) : fderiv ℝ H (s,t) (1,0) = t • (y - x) := by
    have d := ((hH.differentiable (by norm_num)) (s,t)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    have d' : HasDerivAt (H ∘ fun r => (r,t)) (t • (y - x)) s :=
      HasDerivAt.const_add o (HasDerivAt.const_smul t
        (HasDerivAt.const_add (x - o) (by
          simpa only [id_eq, one_smul] using (hasDerivAt_id s).smul_const (y - x))))
    exact d.unique d'
  have second (s t : ℝ) : fderiv ℝ H (s,t) (0,1) = (x - o) + s • (y - x) := by
    have d := ((hH.differentiable (by norm_num)) (s,t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    have d' : HasDerivAt (H ∘ fun r => (s,r)) ((x - o) + s • (y - x)) t :=
      HasDerivAt.const_add o (by
        simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const ((x - o) + s • (y - x)))
    exact d.unique d'
  have square (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      matrixCurvature connection (H (s,t))
        (fderiv ℝ H (s,t) (1,0)) (fderiv ℝ H (s,t) (0,1)) = 0 := by
    apply flat _ _ _ _
    have mid := convex.lineMap_mem hx hy (Ioo_subset_Icc_self hs)
    have inside := convex.lineMap_mem ho mid (Ioo_subset_Icc_self ht)
    convert inside using 1
    simp only [H, AffineMap.lineMap_apply_module']
    have insidePoint : (s • (y - x) + x) - o = x - o + s • (y - x) := by abel
    rw [insidePoint, add_comm o]
  let a := coefficientSlice (pullCoefficient connection H (0,1))
    (continuous_pullCoefficient connection.continuous hH (0,1))
  let b (t : ℝ) : C(Time,A) :=
    ⟨fun s => pullCoefficient connection H (1,0) (s.val,t),
      (continuous_pullCoefficient connection.continuous hH (1,0)).comp
        (continuous_subtype_val.prodMk continuous_const)⟩
  have a₀ : a 0 = radialCoefficient connection o (x - o) := by
    ext t
    change -connection (H (0,t.val)) (fderiv ℝ H (0,t.val) (0,1)) = _
    rw [second]
    simp [H, radialCoefficient]
  have a₁ : a 1 = radialCoefficient connection o (y - o) := by
    ext t
    have sum : (x - o) + (y - x) = y - o := by abel
    change -connection (H (1,t.val)) (fderiv ℝ H (1,t.val) (0,1)) = _
    rw [second]
    have base : H (1,t.val) = o + t.val • (y - o) := by
      dsimp only [H]
      rw [one_smul, sum]
    rw [one_smul, sum, base]
    rfl
  have b₀ : b 0 = radialCoefficient connection o 0 := by
    ext t
    change -connection (H (t.val,0)) (fderiv ℝ H (t.val,0) (1,0)) = _
    rw [first]
    simp [H, radialCoefficient]
  have b₁ : b 1 = radialCoefficient connection x (y - x) := by
    ext t
    have base : o + (x - o + t.val • (y - x)) = x + t.val • (y - x) := by abel
    change -connection (H (t.val,1)) (fderiv ℝ H (t.val,1) (1,0)) = _
    rw [first]
    simp [H, radialCoefficient, base]
  have eq := transport_boundary_of_matrixCurvature_zero connection smooth H hH square
  change solution (a 1) endTime * solution (b 0) endTime =
    solution (b 1) endTime * solution (a 0) endTime at eq
  rw [a₀, a₁, b₀, b₁] at eq
  change radialTransport connection o (y - o) * radialTransport connection o 0 =
    radialTransport connection x (y - x) * radialTransport connection o (x - o) at eq
  simpa only [radialTransport_zero, mul_one] using eq

/-- The radial frame is invertible at each point. -/
theorem isUnit_radialTransport (connection : C(E,E →L[ℝ] A)) (o x : E) :
    IsUnit (radialTransport connection o (x - o)) :=
  isUnit_solution_endTime (radialCoefficient connection o (x - o))

/-- The radial frame on an open convex flat region is parallel in every
direction. Its derivative is v ↦ −A(v) times the frame. -/
theorem hasFDerivAt_parallelRadialFrame_of_flat (connection : C(E,E →L[ℝ] A))
    (smooth : ContDiff ℝ 1 connection) {U : Set E} (openU : IsOpen U) (convex : Convex ℝ U)
    (flat : ∀ x ∈ U, ∀ v w, matrixCurvature connection x v w = 0)
    {o x : E} (ho : o ∈ U) (hx : x ∈ U) :
    HasFDerivAt (fun y => radialTransport connection o (y - o))
      ((-(connection x)).smulRight (radialTransport connection o (x - o))) x := by
  let u := radialTransport connection o (x - o)
  have dsub := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const x
  change HasFDerivAt (fun y : E => y - x) (ContinuousLinearMap.id ℝ E) x at dsub
  have outer : HasFDerivAt (radialTransport connection x) (-(connection x)) (x - x) := by
    rw [sub_self]
    exact hasFDerivAt_radialTransport connection x
  have d₀ := outer.comp (f := fun y : E => y - x) x dsub
  have d : HasFDerivAt (fun y => radialTransport connection x (y - x) * u)
      ((-(connection x)).smulRight u) x := by
    refine (d₀.mul' (hasFDerivAt_const u x)).congr_fderiv ?_
    ext v
    simp
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [openU.mem_nhds hx] with y hy
  exact radialTransport_triangle_of_flat connection smooth convex flat ho hx hy

/-- On a convex flat patch, transport along a C¹ path is the radial
transport of its endpoints. This identifies the local ODE transport
with the transport given by the parallel frame. -/
theorem solution_eq_radialTransport_of_flat (connection : C(E,E →L[ℝ] A))
    (smooth : ContDiff ℝ 1 connection) {U : Set E} (openU : IsOpen U) (convex : Convex ℝ U)
    (flat : ∀ x ∈ U, ∀ v w, matrixCurvature connection x v w = 0)
    (path : ℝ → E) (pathSmooth : ContDiff ℝ 1 path) (inside : MapsTo path (Icc 0 1) U) :
    let coefficient : C(Time,A) :=
      ⟨fun t => -connection (path t.val) (deriv path t.val),
        ((connection.continuous.comp (pathSmooth.continuous.comp continuous_subtype_val)).clm_apply
          ((pathSmooth.continuous_deriv le_rfl).comp continuous_subtype_val)).neg⟩
    solution coefficient endTime = radialTransport connection (path 0) (path 1 - path 0) := by
  let r := fun y => radialTransport connection (path 0) (y - path 0)
  let coefficient : C(Time,A) :=
    ⟨fun t => -connection (path t.val) (deriv path t.val),
      ((connection.continuous.comp (pathSmooth.continuous.comp continuous_subtype_val)).clm_apply
        ((pathSmooth.continuous_deriv le_rfl).comp continuous_subtype_val)).neg⟩
  have frameDerivative (x : E) (hx : x ∈ U) :
      HasFDerivAt r ((-(connection x)).smulRight (r x)) x :=
    hasFDerivAt_parallelRadialFrame_of_flat connection smooth openU convex flat
      (inside (by simp)) hx
  have frameContinuous : ContinuousOn r U :=
    fun x hx => (frameDerivative x hx).continuousAt.continuousWithinAt
  let u : C(Time,A) := ⟨fun t => r (path t.val),
    (frameContinuous.comp pathSmooth.continuous.continuousOn inside).restrict⟩
  have initial : u zeroTime = 1 := by
    change radialTransport connection (path 0) (path 0 - path 0) = 1
    simp
  have ode (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (extend u) (extend coefficient t * extend u t) t := by
    have dpath := ((pathSmooth.differentiable one_ne_zero) t).hasDerivAt
    have tmem : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have d := (frameDerivative (path t) (inside tmem)).comp_hasDerivAt t dpath
    have near : extend u =ᶠ[𝓝 t] r ∘ path := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact extend_coe u ⟨s,Ioo_subset_Icc_self hs⟩
    refine (d.congr_of_eventuallyEq near).congr_deriv ?_
    rw [extend_coe coefficient ⟨t,tmem⟩, extend_coe u ⟨t,tmem⟩]
    rfl
  exact (DFunLike.congr_fun (solution_eq_of_ode coefficient u initial ode) endTime).symm

end NonlinearHodge.PaperGeometry.RelativeHolonomy
