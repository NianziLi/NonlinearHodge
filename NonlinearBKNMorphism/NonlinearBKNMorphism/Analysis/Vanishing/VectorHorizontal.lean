import NonlinearBKNMorphism.Analysis.Vanishing.VectorTautological

/-!
# Horizontal lift and vertical metric of the potential form

The horizontal lift is characterized both by parallel transport and by
orthogonality to the fibers. The form on the vertical tangent space
is twice the original metric after identifying the vertical tangent
space with the fiber. The horizontal trace is the mean curvature pairing.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Complex ChernLu
open scoped RealInnerProductSpace

variable {E W S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [TopologicalSpace S]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    {c : OpenPartialHomeomorph S E} [FiniteDimensional ℂ W]

local instance horizontalReal (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] :
    InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W
local instance horizontalComplete : CompleteSpace W := FiniteDimensional.completeSpace ℂ W

namespace MetricFrame

variable (F : MetricFrame W V c)

local notation "A" => Metric.connection (J F)
local notation "T" => E × W

/-- Chern horizontal lift in local holomorphic coordinates. -/
def lift (p : T) (v : E) : T :=
  (v, -(F.J p.1).symm (Chern.column F.J (fun u a => A p.1 u a) p.1 v p.2))

theorem lift_fst (p : T) (v : E) : (F.lift p v).1 = v := rfl

variable {p : E × W} (hp : p.1 ∈ c.target)

include hp in
theorem vertical_lift (v : E) : F.vertical p (F.lift p v) = 0 := by
  rw [F.vertical_apply hp]
  simp [lift]

include hp in
theorem vertical_fiber (a : W) : F.vertical p (0,a) = F.J p.1 a := by
  rw [F.vertical_apply hp]
  simp [Chern.column]

include hp in
theorem parallel_iff (v : T) :
    F.vertical p v = 0 ↔ v = F.lift p v.1 := by
  constructor
  · intro hv
    rw [F.vertical_apply hp] at hv
    refine Prod.ext rfl ?_
    apply (F.J p.1).injective
    simp only [lift,map_neg,ContinuousLinearEquiv.apply_symm_apply]
    exact eq_neg_of_add_eq_zero_right hv
  intro hv
  exact hv.symm ▸ F.vertical_lift hp v.1

include hp in
theorem mixed (v : T) (a : W) :
    F.omega p ![v,(0,a)] = 2 * ⟪I • F.vertical p v,F.J p.1 a⟫ := by
  rw [F.omega_apply hp,F.vertical_fiber hp]
  have hz : component A (0 : E) = 0 := by funext x; exact map_zero _
  simp [curvature,hz]

include hp in
/-- The distribution induced by the form is exactly the Chern distribution. -/
theorem orthogonal_iff (v : T) :
    (∀ a : W, F.omega p ![v,(0,a)] = 0) ↔ v = F.lift p v.1 := by
  rw [← F.parallel_iff hp]
  constructor
  · intro h
    have hz := h ((F.J p.1).symm (I • F.vertical p v))
    rw [F.mixed hp,ContinuousLinearEquiv.apply_symm_apply,real_inner_self_eq_norm_sq] at hz
    simpa [norm_smul] using hz
  intro h a
  rw [F.mixed hp,h,smul_zero,inner_zero_left,mul_zero]

include hp in
/-- Vertical metric in the canonical identification with the original fiber. -/
theorem fiber_metric (a b : W) :
    F.omega p ![(0,a),I • ((0,b) : T)] =
      2 * ⟪F.frame p.1 a,F.frame p.1 b⟫ := by
  change F.omega p ![(0,a),(I • (0 : E),I • b)] = _
  rw [smul_zero,F.mixed hp,F.vertical_fiber hp,map_smul]
  have hi (v w : W) : ⟪I • v,I • w⟫ = ⟪v,w⟫ := by
    rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,
      inner_smul_left,inner_smul_right,conj_I,← mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul]
  have hn (v : W) : ‖F.frame p.1 v‖ = ‖F.J p.1 v‖ := F.exists_matrix.choose_spec.1 _ hp v
  rw [hi,real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← map_add, ← map_add]
  simp only [hn]

include hp in
/-- The horizontal part of the potential form is the curvature pairing. -/
theorem horizontal_curvature (v w : E) :
    F.omega p ![F.lift p v,F.lift p w] =
      ⟪(-I) • curvature A p.1 v w (F.tautological p),F.tautological p⟫ := by
  rw [F.omega_apply hp,F.vertical_lift hp,smul_zero,inner_zero_left,mul_zero,zero_add]
  rfl

include hp in
/-- qφ is the mean curvature pairing in an orthonormal frame. -/
theorem horizontal_trace {n : ℕ} (e : Module.Basis (Fin n) ℂ E) :
    (∑ i, F.omega p ![F.lift p (e i),F.lift p (I • e i)]) =
      ⟪mean A p.1 e (F.tautological p),F.tautological p⟫ := by
  simp only [F.horizontal_curvature hp,mean,_root_.sum_apply,_root_.smul_apply,sum_inner]

end MetricFrame

end NonlinearBKNMorphism.Vanishing.Vector
