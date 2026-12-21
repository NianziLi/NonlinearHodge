import NonlinearBKNMorphism.Analysis.ComplexAnalysis.BarFlatness

/-!
# Holomorphic changes of solution frame

On an overlap, the change from V-coordinates to U-coordinates
is U⁻¹ V. The common left connection term cancels after differentiating
the identity U (U⁻¹ V) = V. The changes obey the cocycle identities.
-/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault

open Filter Set
open scoped Matrix.Norms.Elementwise ContDiff ComplexConjugate Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {x : E}

variable {A : E → E → Square n} {U : E → Square n}

variable {V W : E → Square n} {S T : Set E}

def frameChange (U V : E → Square n) (x : E) : Square n := (U x)⁻¹ * V x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem frameChange_apply (hu : IsUnit (U x)) (V : E → Square n) :
    U x * frameChange U V x = V x :=
  Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem frameChange_unit (hu : IsUnit (U x)) (hv : IsUnit (V x)) :
    IsUnit (frameChange U V x) :=
  (Matrix.isUnit_nonsing_inv_iff.mpr hu).mul hv

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem frameChange_self (hu : IsUnit (U x)) : frameChange U U x = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem frameChange_cocycle (U : E → Square n) (hv : IsUnit (V x)) (W : E → Square n) :
    frameChange U V x * frameChange V W x = frameChange U W x := by
  change (U x)⁻¹ * V x * frameChange V W x = _
  rw [mul_assoc,frameChange_apply hv]
  rfl

theorem frameChange_smooth (hU : ContDiffAt ℝ ∞ U x) (hu : IsUnit (U x))
    (hV : ContDiffAt ℝ ∞ V x) : ContDiffAt ℝ ∞ (frameChange U V) x :=
  matrix_mul_smooth (matrix_inv_smooth hU hu) hV

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

theorem SolvesAt.transition_zero (hU : SolvesAt A U S x) (hV : SolvesAt A V T x)
    {v : E} (hs : v ∈ S) (ht : v ∈ T) : barD (frameChange U V) x v = 0 := by
  have he : (fun y => U y * frameChange U V y) =ᶠ[𝓝 x] V :=
    (matrix_eventually_unit hU.smooth.continuousAt hU.unit).mono fun _ hy =>
      frameChange_apply hy V
  have hc := frameChange_smooth hU.smooth hU.unit hV.smooth
  have hd := barD_congr he v
  rw [barD_matrix_mul (hU.smooth.differentiableAt (by simp)) (hc.differentiableAt (by simp)),
    hU.equation v hs,hV.equation v ht,mul_assoc,frameChange_apply hU.unit] at hd
  apply hU.unit.mul_right_inj.mp
  rw [mul_zero]
  exact add_left_cancel (hd.trans (add_zero _).symm)

theorem SolvesAt.transition_holomorphic (hU : SolvesAt A U univ x)
    (hV : SolvesAt A V univ x) : DifferentiableAt ℂ (frameChange U V) x :=
  differentiableAt_of_barD_eq_zero
    ((frameChange_smooth hU.smooth hU.unit hV.smooth).differentiableAt (by simp))
    (fun v => hU.transition_zero hV (mem_univ v) (mem_univ v))

theorem FrameOn.transition_holomorphic (hU : FrameOn A U S) (hV : FrameOn A V T) :
    DifferentiableOn ℂ (frameChange U V) (S ∩ T) :=
  fun _ hx => ((hU.solves hx.1).transition_holomorphic (hV.solves hx.2)).differentiableWithinAt

theorem SolvesAt.post_holomorphic (hU : SolvesAt A U S x)
    (hv : IsUnit (V x)) (hs : ContDiffAt ℝ ∞ V x) (hd : DifferentiableAt ℂ V x) :
    SolvesAt A (fun y => U y * V y) S x := by
  refine ⟨matrix_mul_smooth hU.smooth hs,hU.unit.mul hv,?_⟩
  intro v hc
  rw [barD_matrix_mul (hU.smooth.differentiableAt (by simp)) (hs.differentiableAt (by simp)),
    barD_eq_zero_of_differentiableAt hd,hU.equation v hc,mul_zero,add_zero,mul_assoc]

end NonlinearBKNMorphism.Dolbeault
