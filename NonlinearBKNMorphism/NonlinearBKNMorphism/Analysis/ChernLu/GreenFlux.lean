import NonlinearBKNMorphism.Analysis.ChernLu.Gauge
import NonlinearBKNMorphism.Analysis.Integration.Balanced

/-!
# Local first-order currents for the two Green formulas

Write X for a constant real tangent vector in a holomorphic chart and Y
for iX. In a unitary frame we differentiate the real part of the two
Hermitian pairings with D_X a ± i D_Y a. No equation on a is required.
The last lemma transports the alternating derivative across charts.
-/

noncomputable section

open Complex Filter
open scoped Topology RealInnerProductSpace

namespace NonlinearBKNMorphism.ChernLu.Flux

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]

local instance : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W

variable {A : E → W →L[ℝ] W} {a b : E → W} {x : E}

def pair (a b : E → W) (y : E) := ⟪a y, b y⟫

private theorem metric (hA : UnitaryAt A x) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (v : E) :
    fderiv ℝ (pair a b) x v = ⟪cov A v a x, b x⟫ + ⟪a x, cov A v b x⟫ := by
  unfold pair
  rw [(ha.hasFDerivAt.inner ℝ hb.hasFDerivAt).fderiv]
  simp [cov, inner_add_left, inner_add_right]
  linarith only [hA.skew.self_of_nhds (a x) (b x)]

private theorem metric_I (hA : UnitaryAt A x) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (v : E) :
    fderiv ℝ (pair (I • a) b) x v = ⟪I • cov A v a x, b x⟫ + ⟪I • a x, cov A v b x⟫ := by
  rw [metric hA (ha.const_smul I) hb]
  simp only [cov, fderiv_const_smul_field, Pi.smul_apply, smul_apply, hA.complex, smul_add]

/-- Scalar component of the current, without the final factor 1/4. -/
def component (k : ℝ) (a u w : E → W) : E → ℝ :=
  pair u a + k • pair (I • w) a

private theorem component_d (k : ℝ) (hA : UnitaryAt A x) (ha : DifferentiableAt ℝ a x)
    {u w : E → W} (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x)
    (v : E) :
    fderiv ℝ (component k a u w) x v =
      (⟪cov A v u x, a x⟫ + ⟪u x, cov A v a x⟫) +
      k * (⟪I • cov A v w x, a x⟫ + ⟪I • w x, cov A v a x⟫) := by
  have h1 : DifferentiableAt ℝ (pair u a) x := hu.inner ℝ ha
  have h2 : DifferentiableAt ℝ (pair (I • w) a) x := (hw.const_smul I).inner ℝ ha
  unfold component
  rw [fderiv_add h1 (h2.const_smul k), fderiv_const_smul h2,
    add_apply, smul_apply, smul_eq_mul, metric hA hu ha, metric_I hA hw ha]

theorem cov_differentiable (hA : UnitaryAt A x) (ha : ContDiffAt ℝ 2 a x) (v : E) :
    DifferentiableAt ℝ (cov A v a) x := by
  have h := (ha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (h.clm_apply (differentiableAt_const _)).add
    (hA.deriv.clm_apply (ha.differentiableAt (by norm_num)))

def localTrace (k : ℝ) (X Y : E → W →L[ℝ] W) (a : E → W) (x r s : E) : ℝ :=
  (fderiv ℝ (component k a (cov X r a) (cov Y s a)) x r +
    fderiv ℝ (component (-k) a (cov Y s a) (cov X r a)) x s) / 4

private theorem expand {X Y : E → W →L[ℝ] W} (k : ℝ)
    (hX : UnitaryAt X x) (hY : UnitaryAt Y x) (ha : ContDiffAt ℝ 2 a x)
    (r s : E) :
    localTrace k X Y a x r s =
    let u := cov X r a
    let w := cov Y s a
    (⟪cov X r u x, a x⟫ + ⟪u x, u x⟫ + k * (⟪I • cov X r w x, a x⟫ + ⟪I • w x, u x⟫) +
     (⟪cov Y s w x, a x⟫ + ⟪w x, w x⟫ - k * (⟪I • cov Y s u x, a x⟫ + ⟪I • u x, w x⟫))) / 4 := by
  have h := ha.differentiableAt (by norm_num)
  have hu := cov_differentiable hX ha r
  have hw := cov_differentiable hY ha s
  rw [localTrace, component_d k hX h hu hw, component_d (-k) hY h hw hu, neg_mul,
    ← sub_eq_add_neg]

private theorem skew_I (u w : W) : ⟪I • u, w⟫ = -⟪I • w, u⟫ := by
  rw [real_inner_comm u (I • w), real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ,
    inner_smul_left, inner_smul_right]
  simp

theorem prime {X Y : E → W →L[ℝ] W}
    (hX : UnitaryAt X x) (hY : UnitaryAt Y x) (ha : ContDiffAt ℝ 2 a x)
    (r s : E) :
    localTrace (-1) X Y a x r s =
    let u := cov X r a
    let w := cov Y s a
    ‖(2 : ℝ)⁻¹ • (u x - I • w x)‖ ^ 2 -
      (-(inner ℂ (cov X r u x + cov Y s w x - I • cov X r w x + I • cov Y s u x)
        (a x)).re / 4) := by
  rw [expand _ hX hY ha]
  dsimp only
  rw [show ∀ b c : W, (inner ℂ b c).re = ⟪b,c⟫ from fun _ _ => rfl]
  simp only [inner_sub_left, inner_add_left, norm_smul, mul_pow, Real.norm_eq_abs, abs_inv,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), norm_sub_sq_real, norm_I, one_mul,
    real_inner_self_eq_norm_sq]
  rw [skew_I (cov X r a x), real_inner_comm (I • cov Y s a x)]
  ring

theorem bar {X Y : E → W →L[ℝ] W}
    (hX : UnitaryAt X x) (hY : UnitaryAt Y x) (ha : ContDiffAt ℝ 2 a x)
    (r s : E) :
    localTrace 1 X Y a x r s =
    let u := cov X r a
    let w := cov Y s a
    ‖(2 : ℝ)⁻¹ • (u x + I • w x)‖ ^ 2 -
      (-(inner ℂ (cov X r u x + cov Y s w x + I • cov X r w x - I • cov Y s u x)
        (a x)).re / 4) := by
  rw [expand _ hX hY ha]
  dsimp only
  rw [show ∀ b c : W, (inner ℂ b c).re = ⟪b,c⟫ from fun _ _ => rfl]
  simp only [inner_sub_left, inner_add_left, norm_smul, mul_pow, Real.norm_eq_abs, abs_inv,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), norm_add_sq_real, norm_I, one_mul,
    real_inner_self_eq_norm_sq]
  rw [skew_I (cov X r a x), real_inner_comm (I • cov Y s a x)]
  ring

/-- A scalar current in a second coordinate system. -/
def pullComponent (α : E → E →L[ℝ] ℝ) (P : E → E) (v y : E) : ℝ :=
  α (P y) (fderiv ℝ P y v)

private theorem pull_deriv {α : E → E →L[ℝ] ℝ} {P : E → E}
    (hα : DifferentiableAt ℝ α (P x)) (hP : ContDiffAt ℝ 2 P x) (v w : E) :
    fderiv ℝ (pullComponent α P w) x v =
      α (P x) (fderiv ℝ (fderiv ℝ P) x v w) +
      fderiv ℝ α (P x) (fderiv ℝ P x v) (fderiv ℝ P x w) := by
  have h := (hP.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hp := h.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have hh := (hα.hasFDerivAt.comp x (hP.differentiableAt (by norm_num)).hasFDerivAt).clm_apply hp
  unfold pullComponent
  simp only [Function.comp_apply] at hh
  rw [hh.fderiv]
  simp

/-- Only the values of the current, not its derivatives, are compared
across trivializations. The second derivatives of the change of charts
cancel by the symmetry of the Hessian. -/
theorem alternating {α : E → E →L[ℝ] ℝ} {P : E → E}
    (hα : DifferentiableAt ℝ α (P x)) (hP : ContDiffAt ℝ 2 P x) (r s : E)
    {X Y : E → W →L[ℝ] W} {k : ℝ}
    (hx : pullComponent α P r =ᶠ[𝓝 x] (-(4:ℝ)⁻¹) • component (-k) a (cov Y s a) (cov X r a))
    (hy : pullComponent α P s =ᶠ[𝓝 x] (4:ℝ)⁻¹ • component k a (cov X r a) (cov Y s a)) :
    fderiv ℝ α (P x) (fderiv ℝ P x r) (fderiv ℝ P x s) -
      fderiv ℝ α (P x) (fderiv ℝ P x s) (fderiv ℝ P x r) =
      localTrace k X Y a x r s := by
  have h := congrArg (fun d : E →L[ℝ] ℝ => d r) (hy.fderiv_eq (𝕜 := ℝ))
  have h' := congrArg (fun d : E →L[ℝ] ℝ => d s) (hx.fderiv_eq (𝕜 := ℝ))
  simp only [pull_deriv hα hP, hP.isSymmSndFDerivAt (by simp) s r] at h h'
  simp only [fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul] at h h'
  unfold localTrace
  linarith only [h,h']

end NonlinearBKNMorphism.ChernLu.Flux

