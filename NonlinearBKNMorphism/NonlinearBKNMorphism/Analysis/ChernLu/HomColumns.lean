import NonlinearBKNMorphism.Analysis.ChernLu.ChernGluing

/-!
# Unitary coordinates on the Hom bundle

Columns represent maps from the standard Hermitian space. The two
commuting actions on these coordinates are precomposition on the
source and postcomposition on the target.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart

open Complex Filter
open scoped ComplexConjugate ContDiff Topology

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

local notation "U" => EuclideanSpace ℂ ι
local notation "F" => Columns ι V
local notation "e" => EuclideanSpace.basisFun ι ℂ

/-- Evaluate a tensor given by its columns. -/
def eval : F ≃L[ℂ] (U →L[ℂ] V) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun a => ((e).toBasis.constr ℂ a.ofLp).toContinuousLinearMap
    map_add' := by
      intro a b
      apply ContinuousLinearMap.ext
      intro v
      rw [← (e).sum_repr v]
      simp [map_sum, Finset.sum_add_distrib, smul_add]
    map_smul' := by
      intro c a
      apply ContinuousLinearMap.ext
      intro v
      rw [← (e).sum_repr v]
      simp [map_sum]
    invFun := fun f => WithLp.toLp 2 fun i => f (e i)
    left_inv := by
      intro a
      ext i
      simp
    right_inv := by
      intro f
      apply ContinuousLinearMap.ext
      intro v
      rw [← (e).sum_repr v]
      simp }

@[simp] theorem eval_basis (a : F) (i : ι) : eval a (e i) = a i := by
  change (e).toBasis.constr ℂ a.ofLp ((e).toBasis i) = _
  rw [Module.Basis.constr_basis]

theorem eval_apply (a : F) (v : U) : eval a v = ∑ i, v i • a i := by
  conv_lhs => rw [← (e).sum_repr v]
  simp only [map_sum, map_smul, eval_basis]
  simp only [OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul]

theorem ext {a b : F} (h : ∀ v : U, eval a v = eval b v) : a = b :=
  eval.injective (ContinuousLinearMap.ext h)

def pre : (U →L[ℂ] U) →L[ℂ] F →L[ℂ] F :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => eval.symm.toContinuousLinearMap.comp
      (((ContinuousLinearMap.compL ℂ U U V).flip A).comp eval.toContinuousLinearMap)
    map_add' := by
      intro A B
      apply ContinuousLinearMap.ext
      intro a
      simp only [map_add, _root_.add_apply, ContinuousLinearMap.comp_apply]
    map_smul' := by
      intro c A
      apply ContinuousLinearMap.ext
      intro a
      simp only [map_smul, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        RingHom.id_apply] }

def post : (V →L[ℂ] V) →L[ℂ] F →L[ℂ] F :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => eval.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℂ U V V A).comp eval.toContinuousLinearMap)
    map_add' := by
      intro A B
      apply ContinuousLinearMap.ext
      intro a
      simp only [map_add, _root_.add_apply, ContinuousLinearMap.comp_apply]
    map_smul' := by
      intro c A
      apply ContinuousLinearMap.ext
      intro a
      simp only [map_smul, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        RingHom.id_apply] }

theorem eval_pre (A : U →L[ℂ] U) (a : F) (v : U) :
    eval (pre A a) v = eval a (A v) := by
  change eval (eval.symm ((eval a).comp A)) v = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem eval_post (A : V →L[ℂ] V) (a : F) (v : U) :
    eval (post A a) v = A (eval a v) := by
  change eval (eval.symm (A.comp (eval a))) v = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem pre_apply (A : U →L[ℂ] U) (a : F) (j : ι) :
    pre A a j = ∑ k, A (e j) k • a k := by
  rw [← eval_basis, eval_pre, eval_apply]

theorem post_apply (A : V →L[ℂ] V) (a : F) (j : ι) :
    post A a j = A (a j) := by
  rw [← eval_basis, eval_post, eval_basis]

theorem commute (A : U →L[ℂ] U) (D : V →L[ℂ] V) (a : F) :
    pre A (post D a) = post D (pre A a) := by
  apply ext
  intro v
  rw [eval_pre, eval_post, eval_post, eval_pre]

theorem pre_adjoint (A D : U →L[ℂ] U)
    (h : ∀ v w, inner ℂ (A v) w = inner ℂ v (D w)) (a b : F) :
    inner ℂ (pre A a) b = inner ℂ a (pre D b) := by
  have he (j k : ι) : conj (A (e j) k) = D (e k) j := by
    have H := h (e j) (e k)
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right, map_one, one_mul] using H
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [pre_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right, he]
  rw [Finset.sum_comm]

theorem pre_skew (A : U →L[ℂ] U)
    (h : ∀ v w, inner ℂ (A v) w + inner ℂ v (A w) = 0) (a b : F) :
    inner ℂ (pre A a) b + inner ℂ a (pre A b) = 0 := by
  have hh (v w : U) : inner ℂ (A v) w = inner ℂ v ((-A) w) := by
    rw [_root_.neg_apply, inner_neg_right]
    exact eq_neg_of_add_eq_zero_left (h v w)
  rw [pre_adjoint A (-A) hh, map_neg, _root_.neg_apply, inner_neg_right,
    neg_add_cancel]

theorem post_skew (D : V →L[ℂ] V)
    (h : ∀ v w, inner ℂ (D v) w + inner ℂ v (D w) = 0) (a b : F) :
    inner ℂ (post D a) b + inner ℂ a (post D b) = 0 := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
  simp only [post_apply, h, Finset.sum_const_zero]

/-- The transformation of a Hom tensor by two simultaneous frame changes. -/
def tensor (A : U ≃L[ℂ] U) (D : V ≃L[ℂ] V) : F ≃L[ℂ] F :=
  LinearEquiv.toContinuousLinearEquiv {
    toLinearMap := ((post D.toContinuousLinearMap).comp
      (pre A.symm.toContinuousLinearMap)).toLinearMap
    invFun := fun a => post D.symm.toContinuousLinearMap (pre A.toContinuousLinearMap a)
    left_inv := by
      intro a
      apply ext
      intro v
      change eval (post D.symm.toContinuousLinearMap (pre A.toContinuousLinearMap
        (post D.toContinuousLinearMap (pre A.symm.toContinuousLinearMap a)))) v = eval a v
      simp only [eval_post,
        eval_pre, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    right_inv := by
      intro a
      apply ext
      intro v
      change eval (post D.toContinuousLinearMap (pre A.symm.toContinuousLinearMap
        (post D.symm.toContinuousLinearMap (pre A.toContinuousLinearMap a)))) v = eval a v
      simp only [eval_post,
        eval_pre, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] }

theorem tensor_apply (A : U ≃L[ℂ] U) (D : V ≃L[ℂ] V) (a : F) :
    tensor A D a = post D.toContinuousLinearMap (pre A.symm.toContinuousLinearMap a) := rfl

theorem eval_tensor (A : U ≃L[ℂ] U) (D : V ≃L[ℂ] V) (a : F) (v : U) :
    eval (tensor A D a) v = D (eval a (A.symm v)) := by
  rw [tensor_apply, eval_post, eval_pre]
  rfl

theorem tensor_eq (A : U ≃L[ℂ] U) (D : V ≃L[ℂ] V) {a b : F}
    (h : ∀ v : U, eval b (A v) = D (eval a v)) : b = tensor A D a := by
  apply ext
  intro v
  obtain ⟨v,rfl⟩ := A.surjective v
  rw [eval_tensor, A.symm_apply_apply, h]

theorem isometry (A : U ≃L[ℂ] U) (D : V ≃L[ℂ] V)
    (ha : ∀ v w, inner ℂ (A v) (A w) = inner ℂ v w)
    (hd : ∀ v w, inner ℂ (D v) (D w) = inner ℂ v w) (a b : F) :
    inner ℂ (tensor A D a) (tensor A D b) = inner ℂ a b := by
  have h (v w : U) : inner ℂ (A.symm v) w = inner ℂ v (A w) := by
    rw [← ha (A.symm v), A.apply_symm_apply]
  have he : pre A.toContinuousLinearMap (pre A.symm.toContinuousLinearMap b) = b := by
    apply ext
    intro v
    rw [eval_pre, eval_pre, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      A.symm_apply_apply]
  rw [tensor_apply, tensor_apply]
  have hpost (z t : F) : inner ℂ (post D.toContinuousLinearMap z)
      (post D.toContinuousLinearMap t) = inner ℂ z t := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [post_apply, ContinuousLinearEquiv.coe_coe, hd]
  rw [hpost, pre_adjoint A.symm.toContinuousLinearMap A.toContinuousLinearMap h, he]

theorem gram {A A' L : U ≃L[ℂ] U} {D D' K : V ≃L[ℂ] V}
    (ha : ∀ v w, inner ℂ (A v) (A w) = inner ℂ (A' (L v)) (A' (L w)))
    (hd : ∀ v w, inner ℂ (D v) (D w) = inner ℂ (D' (K v)) (D' (K w))) (a b : F) :
    inner ℂ (tensor A D a) (tensor A D b) =
      inner ℂ (tensor A' D' (tensor L K a)) (tensor A' D' (tensor L K b)) := by
  let C := A.symm.trans (L.trans A')
  let H := D.symm.trans (K.trans D')
  have h (a : F) : tensor A' D' (tensor L K a) = tensor C H (tensor A D a) := by
    apply ext
    intro v
    simp only [C, H, eval_tensor, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [h,h]
  exact (isometry C H (fun v w => by
    simpa [C] using (ha (A.symm v) (A.symm w)).symm) (fun v w => by
    simpa [H] using (hd (D.symm v) (D.symm w)).symm) _ _).symm

end NonlinearBKNMorphism.ChernLu.HomChart

