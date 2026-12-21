import NonlinearBKNMorphism.Analysis.Vanishing.VectorWeitzenbock

/-!
# The local energy formula for a smooth vector-bundle section

In a unitary gauge, the imaginary part of the Hermitian pairing of the
section with its covariant differential is the real primitive of the
pulled-back potential form. Its derivative is the curvature term plus
twice the difference of the two type energies.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Filter Topology Complex ChernLu
open scoped RealInnerProductSpace

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] {n : ℕ}

local instance bundleRealInner (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

def prime (A : OneForm E W) (f : E → W) (x v : E) : W :=
  (2 : ℝ)⁻¹ • (differential A f x v - I • differential A f x (I • v))

def bar (A : OneForm E W) (f : E → W) (x v : E) : W :=
  (2 : ℝ)⁻¹ • (differential A f x v + I • differential A f x (I • v))

/-- The real one-form Im⟨f,Df⟩ in the convention of a conjugate-linear first slot. -/
def current (A : OneForm E W) (f : E → W) (x : E) : E →L[ℝ] ℝ :=
  (innerSL ℝ (I • f x)).comp (differential A f x)

/-- Exterior derivative evaluated on constant directions in a coordinate chart. -/
def dCurrent (A : OneForm E W) (f : E → W) (x v w : E) : ℝ :=
  fderiv ℝ (fun y => current A f y w) x v - fderiv ℝ (fun y => current A f y v) x w

variable {A : OneForm E W} {U : Set E} {x : E} {f : E → W}

private theorem skew_I (u w : W) : ⟪I • u, w⟫ = -⟪I • w, u⟫ := by
  rw [real_inner_comm u (I • w), real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ,
    inner_smul_left, inner_smul_right]
  simp

theorem type_difference (A : OneForm E W) (f : E → W) (x v : E) :
    ‖prime A f x v‖ ^ 2 - ‖bar A f x v‖ ^ 2 =
      ⟪I • differential A f x v,differential A f x (I • v)⟫ := by
  rw [skew_I, real_inner_comm]
  simp only [prime,bar,norm_smul,mul_pow,Real.norm_eq_abs,abs_inv,
    abs_of_pos (by norm_num : (0 : ℝ) < 2),norm_add_sq_real,norm_sub_sq_real]
  ring

theorem current_derivative (hu : UnitaryOn A U) (ho : IsOpen U) (hx : x ∈ U)
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fun y => current A f y w) x v =
      ⟪I • f x,cov (component A v) v (cov (component A w) w f) x⟫ +
        ⟪I • differential A f x v,differential A f x w⟫ := by
  have hd := hf.differentiableAt (by norm_num)
  have hw : DifferentiableAt ℝ (cov (component A w) w f) x :=
    (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const w)).add ((hu.diff x hx w).clm_apply hd)
  change fderiv ℝ (fun y => ⟪(I • f) y,cov (component A w) w f y⟫) x v = _
  rw [fderiv_inner_apply ℝ (hd.const_smul I) hw, fderiv_const_smul_field]
  let g := cov (component A w) w f
  change ⟪I • f x,fderiv ℝ g x v⟫ + ⟪I • fderiv ℝ f x v,g x⟫ =
    ⟪I • f x,fderiv ℝ g x v + component A v x (g x)⟫ +
      ⟪I • (fderiv ℝ f x v + component A v x (f x)),g x⟫
  rw [smul_add, inner_add_left, inner_add_right, ← (hu.atPoint ho hx v).complex]
  linarith only [(hu.atPoint ho hx v).skew.self_of_nhds (I • f x) (g x)]

theorem dCurrent_apply (hu : UnitaryOn A U) (ho : IsOpen U) (hx : x ∈ U)
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    dCurrent A f x v w =
      2 * ⟪I • differential A f x v,differential A f x w⟫ +
        ⟪(-I) • curvature A x v w (f x),f x⟫ := by
  rw [dCurrent,current_derivative hu ho hx hf,current_derivative hu ho hx hf,
    add_sub_add_comm,← inner_sub_right,cov_commutator hf (hu.diff x hx v) (hu.diff x hx w)]
  rw [skew_I (differential A f x w),skew_I (f x),neg_smul,inner_neg_left]
  change -⟪I • curvature A x v w (f x),f x⟫ + _ = _
  ring

/-- The contribution of one complex line to the energy formula in Remark 3.4. -/
theorem dCurrent_plane (hu : UnitaryOn A U) (ho : IsOpen U) (hx : x ∈ U)
    (hf : ContDiffAt ℝ 2 f x) (v : E) :
    dCurrent A f x v (I • v) =
      2 * (‖prime A f x v‖ ^ 2 - ‖bar A f x v‖ ^ 2) +
        ⟪(-I) • curvature A x v (I • v) (f x),f x⟫ := by
  rw [type_difference,dCurrent_apply hu ho hx hf]

/-- Taking the Hermitian trace gives the linear energy formula for an arbitrary section. -/
theorem linear_energy (hu : UnitaryOn A U) (ho : IsOpen U) (hx : x ∈ U)
    (hf : ContDiffAt ℝ 2 f x) (e : Module.Basis (Fin n) ℂ E) :
    (∑ i, ‖bar A f x (e i)‖ ^ 2) = (∑ i, ‖prime A f x (e i)‖ ^ 2) +
      (1/2 : ℝ) * ⟪mean A x e (f x),f x⟫ -
      (1/2 : ℝ) * ∑ i, dCurrent A f x (e i) (I • e i) := by
  simp only [dCurrent_plane hu ho hx hf,mean,_root_.sum_apply,_root_.smul_apply,
    sum_inner,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
  ring


/-- Squared norm of the tautological vector in a holomorphic trivialization. -/
def potential (J : E → W ≃L[ℂ] W) (p : E × W) : ℝ := ‖J p.1 p.2‖ ^ 2

variable {J : E → W ≃L[ℂ] W}

theorem potential_derivative (h : Chern.At J (fun v a => A x v a) x)
    (z : W) (v : E) (b : W) :
    fderiv ℝ (potential J) (x,z) (v,b) =
      2 * ⟪J x z, Chern.column J (fun v a => A x v a) x v z + J x b⟫ := by
  have h₁ := (h.diff.hasFDerivAt.comp (x,z) (hasFDerivAt_fst (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_snd (𝕜 := ℝ))
  have hs : ⟪J x z,A x v (J x z)⟫ = 0 := by
    have h₂ : ⟪A x v (J x z),J x z⟫ + ⟪J x z,A x v (J x z)⟫ = 0 := by
      simpa only [real_inner_eq_re_inner ℂ, RCLike.re_to_complex, add_re, zero_re]
        using congrArg Complex.re (h.metric v (J x z) (J x z))
    rw [real_inner_comm (J x z)] at h₂
    linarith
  change fderiv ℝ (fun p : E × W => ‖(Chern.realMatrix J ∘ Prod.fst) p p.2‖ ^ 2) _ _ = _
  rw [h₁.norm_sq.fderiv]
  simp only [two_smul,_root_.add_apply,← two_mul]
  change 2 * ⟪J x z,J x b + fderiv ℝ (Chern.realMatrix J) x v z⟫ = _
  simp only [Chern.column,inner_add_right,hs,add_zero]
  ring

/-- The primitive of the energy form is the pullback of −dφ∘J/2 along
the graph of the section. The section is allowed to be nonholomorphic. -/
theorem current_eq_potential (h : Chern.At J (fun v a => A x v a) x)
    (hf : DifferentiableAt ℝ f x) (v : E) :
    current A (fun y => J y (f y)) x v =
      -(fderiv ℝ (potential J) (x,f x) (I • v,I • fderiv ℝ f x v)) / 2 := by
  have hc : differential A (fun y => J y (f y)) x v =
      Chern.column J (fun v a => A x v a) x v (f x) + J x (fderiv ℝ f x v) := by
    change fderiv ℝ (fun y => Chern.realMatrix J y (f y)) x v + A x v (J x (f x)) = _
    rw [(h.diff.hasFDerivAt.clm_apply hf.hasFDerivAt).fderiv]
    simp only [Chern.column, _root_.add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply]
    change J x (fderiv ℝ f x v) + _ + _ = _
    abel
  change ⟪I • J x (f x),differential A (fun y => J y (f y)) x v⟫ = _
  rw [potential_derivative h,h.hol,map_smul,← smul_add,← hc,skew_I,real_inner_comm (J x (f x))]
  ring

end NonlinearBKNMorphism.Vanishing.Vector
