import NonlinearBKNMorphism.Geometry.Linearization.CurvedOverlap

/-!
# The vertical connection across nonlinear product coordinates

Fix a real horizontal direction in the base. If the horizontal
coefficient F is merely smooth, its bracket contribution is the
complex-linear part of the real vertical differential of F.
The fiber Christoffel law suffices for the whole connection.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vertical.Native

open Filter Complex Linearization Linearization.Curved
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle
open scoped Topology ContDiff

universe u
set_option maxHeartbeats 400000
variable {B E : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

local notation "U" => B × E

/-- The holomorphic vertical part of a real derivative. -/
def verticalPrime (F : U → E) (x : U) (a : E) : E :=
  splitC true (fderiv ℝ F x (0,a)) (fderiv ℝ F x (0,I • a))

/-- The term evaluated on the value a of a vertical field.
The horizontal coefficient F is for the fixed real base vector Z.1. -/
def coefficient (A : U → E →L[ℝ] E →L[ℂ] E) (F : U → E) (x Z : U) (a : E) : E :=
  -verticalPrime F x a + A x (Z.2 - F x) a

variable {K F G : B × E → E} {x : B × E} {T : B × E → B × E}

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem prime_linear (a : E) : splitC true a (I • a) = a := by
  change (2 : ℂ)⁻¹ • (a - I • I • a) = a
  rw [smul_smul,I_mul_I,neg_one_smul,sub_neg_eq_add,← two_smul ℂ,inv_smul_smul₀ (by norm_num)]

theorem prime_eq (h : RelativeAt K x) (a : E) :
    verticalPrime K x a = verticalD K x a := by
  unfold verticalPrime
  rw [vertical_eq h,vertical_eq h,map_smul,prime_linear]

/-- In the Hessian of a smooth fiberwise holomorphic transition,
either vertical slot is complex-linear even if the other slot is horizontal. -/
theorem hessian_I (hK : ContDiffAt ℝ 2 K x)
    (hr : ∀ᶠ y in 𝓝 x, RelativeAt K y) (Z : U) (a : E) :
    fderiv ℝ (fderiv ℝ K) x (0,I • a) Z =
      I • fderiv ℝ (fderiv ℝ K) x (0,a) Z := by
  let R := ContinuousLinearMap.lsmul ℝ ℂ (E := E) I
  have hs := hK.isSymmSndFDerivAt (by simp)
  have hd := (hK.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he : (fun y => fderiv ℝ K y (0,I • a)) =ᶠ[𝓝 x] R ∘ (fun y => fderiv ℝ K y (0,a)) := by
    filter_upwards [hr] with y hy
    simp only [Function.comp_apply,vertical_eq hy,map_smul]
    rfl
  let d (b : E) := hd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0:B),b) x)
  have h := DFunLike.congr_fun ((d (I • a)).fderiv.symm.trans
    (he.fderiv_eq.trans (R.hasFDerivAt.comp x (d a)).fderiv)) Z
  rw [hs.eq,hs.eq (0,a)]
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.zero_apply,
    map_zero,zero_add,ContinuousLinearMap.flip_apply] at h
  exact h

/-- Only the change of horizontal lifts on the single fiber is differentiated. -/
theorem lift_prime_change (hK : ContDiffAt ℝ 2 K x)
    (hr : ∀ᶠ y in 𝓝 x, RelativeAt K y) (ht : DifferentiableAt ℝ T x)
    (hv : ∀ a, fderiv ℝ T x (0,a) = (0,verticalD K x a))
    (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G (T x)) (v : B)
    (he : ∀ᶠ w in 𝓝 x.2, G (T (x.1,w)) = fderiv ℝ K (x.1,w) (v,F (x.1,w))) (a : E) :
    verticalPrime G (T x) (verticalD K x a) =
      fderiv ℝ (fderiv ℝ K) x (0,a) (v,F x) + verticalD K x (verticalPrime F x a) := by
  let j := fun w : E => (x.1,w)
  have hj := (hasFDerivAt_const (𝕜 := ℝ) x.1 x.2).prodMk (hasFDerivAt_id x.2)
  have hd := (hK.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h₁ := (hg.hasFDerivAt.comp x ht.hasFDerivAt).comp x.2 hj
  have h₂ := (hd.hasFDerivAt.clm_apply
    ((hasFDerivAt_const v x).prodMk hf.hasFDerivAt)).comp x.2 hj
  have e : (G ∘ T) ∘ j =ᶠ[𝓝 x.2] (fun y => fderiv ℝ K y (v,F y)) ∘ j := he
  have ha (b : E) :
      fderiv ℝ G (T x) (0,verticalD K x b) =
      fderiv ℝ (fderiv ℝ K) x (0,b) (v,F x) + verticalD K x (fderiv ℝ F x (0,b)) := by
    have h := DFunLike.congr_fun (h₁.fderiv.symm.trans (e.fderiv_eq.trans h₂.fderiv)) b
    rw [← hv,← vertical_eq hr.self_of_nhds]
    exact h.trans (add_comm _ _)
  rw [verticalPrime,← map_smul,ha,ha,hessian_I hK hr,splitC_add,prime_linear]
  exact congrArg (_ + ·) (splitC_map (verticalD K x).toLinearMap _ _ _)

/-- A fiberwise connection in a smooth, fiberwise holomorphic frame.
The derivative argument is real, so the fiber (0,1)-part is arbitrary. -/
def FiberChange (K : U → E) (A A' : U → E →L[ℝ] E →L[ℂ] E) (x x' : U) : Prop :=
  ∀ w a, fderiv ℝ (fderiv ℝ K) x (0,a) (0,w) +
    A' x' (verticalD K x w) (verticalD K x a) = verticalD K x (A x w a)

/-- Full connection coefficient transformation law. -/
theorem coefficient_change (hK : ContDiffAt ℝ 2 K x)
    (hr : ∀ᶠ y in 𝓝 x, RelativeAt K y) (ht : DifferentiableAt ℝ T x)
    (hv : ∀ a, fderiv ℝ T x (0,a) = (0,verticalD K x a))
    (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G (T x)) (Z : U)
    (he : ∀ᶠ w in 𝓝 x.2, G (T (x.1,w)) = fderiv ℝ K (x.1,w) (Z.1,F (x.1,w)))
    (hs : (fderiv ℝ T x Z).2 = fderiv ℝ K x Z)
    {A A' : U → E →L[ℝ] E →L[ℂ] E} (hc : FiberChange K A A' x (T x)) (a : E) :
    fderiv ℝ (fderiv ℝ K) x Z (0,a) +
        coefficient A' G (T x) (fderiv ℝ T x Z) (verticalD K x a) =
      verticalD K x (coefficient A F x Z a) := by
  have h₀ : G (T x) = fderiv ℝ K x (Z.1,F x) := he.self_of_nhds
  have h₁ : (fderiv ℝ T x Z).2 - G (T x) = verticalD K x (Z.2-F x) := by
    rw [hs,h₀,← map_sub,← vertical_eq hr.self_of_nhds]
    congr 1
    ext <;> simp
  have h₂ : (Z.1,F x) + (0,Z.2-F x) = Z := by simp
  have h₃ := congrArg (fderiv ℝ (fderiv ℝ K) x (0,a)) h₂
  rw [map_add] at h₃
  rw [coefficient,coefficient,lift_prime_change hK hr ht hv hf hg _ he,h₁,
    (hK.isSymmSndFDerivAt (by simp)).eq Z,← h₃,
    map_add,map_neg,← hc]
  abel

end NonlinearBKNMorphism.Vertical.Native
