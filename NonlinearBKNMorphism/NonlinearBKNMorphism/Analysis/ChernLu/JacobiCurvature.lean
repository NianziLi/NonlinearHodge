import NonlinearBKNMorphism.Analysis.ChernLu.CartanPinching
import Batteries.Tactic.OpenPrivate

/-!
# The Jacobi operator and primitive complex geodesics

We use the compact sign for the curvature operator. Its quadratic form
is the negative of the corresponding real sectional curvature.
The maximal Jacobi eigenspace at a primitive unit vector consists
of the complex rotation of that vector alone.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.SymmetricCurvature

open Schwarz Complex Set
open scoped InnerProductSpace Topology

attribute [local instance] InnerProductSpace.complexToReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {T : KahlerTensor V}

section
variable (C : SymmetricCurvature T)

/-- Nonpositive real sectional curvature in the noncompact sign. -/
def Nonpositive : Prop :=
  ∀ a b : V, 0 ≤ ⟪C.op a b b,a⟫_ℝ

theorem skew_op (a b : V) : C.op a b = -C.op b a := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [neg_apply,inner_neg_right,C.tensor,C.tensor,neg_sub]

@[simp] theorem op_self (a : V) : C.op a a = 0 := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [zero_apply,inner_zero_right,C.tensor,sub_self]

theorem op_I (a b : V) : C.op (I • a) b = C.op (I • b) a := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [C.tensor,C.tensor,T.mul₁,T.mul₁,T.mul₂,T.mul₂,conj_I]
  ring

theorem op_right_I (a b : V) : C.op a (I • b) = -C.op (I • a) b := by
  rw [C.skew_op a,C.op_I]

theorem skew_real (a b x y : V) :
    ⟪C.op a b x,y⟫_ℝ = -⟪C.op a b y,x⟫_ℝ := by
  rw [real_inner_comm x (C.op a b y),real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ]
  exact eq_neg_of_add_eq_zero_left (by
    have h := C.skew a b x y
    rw [Complex.add_re,add_comm] at h
    exact h)

theorem jacobi_symm (a x y : V) :
    ⟪C.op x a a,y⟫_ℝ = ⟪C.op y a a,x⟫_ℝ := by
  rw [C.skew_real,C.bianchi x a y,inner_sub_left,C.skew_op a y,
    neg_apply,inner_neg_left]
  have h := C.skew_real x y a a
  linarith [C.skew_real y a x a]

theorem rotate (x y : V) : ⟪I • x,I • y⟫_ℝ = ⟪x,y⟫_ℝ := by
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,inner_smul_left,inner_smul_right,
    ← mul_assoc,conj_I,neg_mul,I_mul_I,neg_neg,one_mul]

theorem rotate_left (x y : V) : ⟪I • x,y⟫_ℝ = -⟪x,I • y⟫_ℝ := by
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,inner_smul_left,inner_smul_right,
    conj_I,neg_mul,map_neg]

theorem ortho_I (x : V) : ⟪I • x,x⟫_ℝ = 0 := by
  have h := rotate_left x x
  rw [real_inner_comm] at h ⊢
  linarith

theorem unit_I {x : V} (h : ‖x‖ = 1) : ‖I • x‖ = 1 := by
  rw [norm_smul,norm_I,h,one_mul]

/-- The negative of the holomorphic sectional curvature on unit vectors. -/
def H (e : V) := ⟪C.op (I • e) e e,I • e⟫_ℝ

theorem H_eq (e : V) : C.H e = 2 * T.K e e := by
  rw [H,real_inner_comm]
  exact C.holomorphic e

theorem H_cont : Continuous C.H := by
  unfold H
  fun_prop

theorem H_smul (s : ℝ) (x : V) : C.H (s • x) = s^4 * C.H x := by
  simp only [H,smul_comm I s,map_smul _ s,smul_apply,
    real_inner_smul_left,real_inner_smul_right]
  ring

/-- The equation of a totally geodesic disk. -/
def Disk (e : V) (k : ℝ) : Prop := C.op (I • e) e e = k • I • e

/-- The positive Jacobi eigenspace corresponding to the curvature of
the disk has real dimension one. -/
def Primitive (e : V) (k : ℝ) : Prop :=
  ‖e‖ = 1 ∧ 0 < k ∧ C.Disk e k ∧
    ∀ x, C.op x e e = k • x → ∃ t : ℝ, x = t • I • e

variable {C} {e x : V} {k : ℝ}

theorem Disk.value (he : C.Disk e k) (hu : ‖e‖ = 1) : C.H e = k := by
  rw [H,show C.op _ _ _ = _ from he,real_inner_smul_left,real_inner_self_eq_norm_sq,
    unit_I hu,one_pow,mul_one]

theorem Primitive.value (he : C.Primitive e k) : C.H e = k := he.2.2.1.value he.1

/-- A maximal Jacobi eigenvector has a commuting complex rotation. -/
theorem Disk.eigen_rotate (he : C.Disk e k) (hk : 0 < k) (hx : C.op x e e = k • x) :
    C.op (I • x) e = 0 := by
  have h := C.parallel x e (I • e) e e
  unfold Disk at he
  rw [he,map_smul _ k,C.complex,hx,smul_comm I k,map_smul _ k,map_smul _ k,
    C.op_I e x,smul_apply,smul_apply,map_smul _ k] at h
  have ht : C.op (I • e) e x = C.op (I • x) e e + k • I • x := by
    rw [C.bianchi (I • e) e x,C.op_I e x,C.skew_op e x,neg_apply,
      C.complex,hx,smul_comm I k,sub_neg_eq_add]
  rw [ht,smul_add] at h
  have hv : C.op (I • x) e e = 0 := by
    apply (smul_eq_zero.mp (show (3 * k) • C.op (I • x) e e = 0 from ?_)).resolve_left
      (by positivity)
    have h' : (3 * k) • C.op (I • x) e e + k • k • I • x = 0 + k • k • I • x := by
      rw [zero_add]
      refine Eq.trans ?_ h.symm
      module
    exact add_right_cancel h'
  apply C.flat _ _
  change ⟪e,C.op (I • x) e (I • x)⟫_ℝ = 0
  rw [real_inner_comm,C.skew_real,hv,inner_zero_left,neg_zero]

theorem Disk.eigen_orthogonal (he : C.Disk e k) (hk : 0 < k)
    {y : V} (hx : C.op x e e = k • x) (hy : C.op y e e = k • y) :
    ⟪I • x,y⟫_ℝ = 0 := by
  have h := C.jacobi_symm e (I • x) y
  rw [he.eigen_rotate hk hx,hy,zero_apply,inner_zero_left,
    real_inner_smul_left,real_inner_comm] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hk.ne'

theorem Disk.central_eigen (he : C.Disk e k) (hx : C.op x e = 0) :
    C.op (C.op (I • e) e x) e e = k • C.op (I • e) e x := by
  have h : C.op (I • e) e x = C.op (I • x) e e := by
    rw [C.bianchi _ e x,C.skew_op e x,hx,C.op_I e x]
    simp
  have ht := C.parallel (I • e) e x e e
  unfold Disk at he
  rw [hx,zero_apply,map_zero,he,map_smul _ k,
    smul_apply,C.op_right_I,neg_apply,smul_neg,
    zero_apply,add_zero] at ht
  rw [← h] at ht
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact ht.symm)

theorem Primitive.central_orth (he : C.Primitive e k) (hx : C.op x e = 0)
    (ho : ⟪x,e⟫_ℝ = 0) : C.op (I • x) e = 0 := by
  obtain ⟨t,ht⟩ := he.2.2.2 _ (he.2.2.1.central_eigen hx)
  have h0 := C.skew_real (I • e) e x (I • e)
  rw [ht,real_inner_smul_left,real_inner_self_eq_norm_sq,unit_I he.1,C.complex,
    show C.op (I • e) e e = k • I • e from he.2.2.1,smul_comm I k,
    smul_smul,I_mul_I,neg_one_smul,smul_neg,inner_neg_left,real_inner_smul_left,
    real_inner_comm x e,ho] at h0
  have ht0 : t = 0 := by linarith
  rw [ht0,zero_smul] at ht
  have hv : C.op (I • x) e e = 0 := by
    rw [C.bianchi _ e x,C.skew_op e x,hx,C.op_I e x] at ht
    simpa using ht
  apply C.flat _ _
  change ⟪e,C.op (I • x) e (I • x)⟫_ℝ = 0
  rw [real_inner_comm,C.skew_real,hv,inner_zero_left,neg_zero]

end

section
variable (C : SymmetricCurvature T)
/-!
## Extremal directions are primitive

Take a maximum of the holomorphic curvature magnitude on a complex
subspace. The first variation gives a totally geodesic disk. The sole
possible obstruction to primitivity is a second Jacobi eigenvector.
Adding and subtracting its rotation contradicts maximality.
-/

open private triple_deriv from NonlinearBKNMorphism.Analysis.ChernLu.SymmetricCurvature

theorem rotated_symm (a b x y : V) : ⟪C.op a b x,I • y⟫_ℝ = ⟪C.op a b y,I • x⟫_ℝ := by
  rw [C.skew_real,C.complex,rotate_left,neg_neg]

theorem variation (e y : V) : HasDerivAt (fun t : ℝ => C.H (e + t • y))
    (4 * ⟪C.op (I • e) e e,I • y⟫_ℝ) 0 := by
  have h : HasDerivAt (fun t : ℝ => e + t • y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add e
  have hi := h.const_smul I
  have hd := (triple_deriv C.op hi h h).inner ℝ hi
  simp only [Pi.smul_apply,zero_smul,add_zero,inner_add_left] at hd
  rw [C.jacobi_symm e (I • y),C.op_I e y,C.jacobi_symm e (I • y),
    C.rotated_symm (I • e) e y e] at hd
  rw [show ∀ u : ℝ, 4 * u = u + (u + u + u) from fun u => by ring]
  exact hd

variable {C} {S : Submodule ℂ V} {e : V} {k : ℝ}

def Maximal (C : SymmetricCurvature T) (S : Submodule ℂ V) (e : V) : Prop :=
  e ∈ S ∧ ‖e‖ = 1 ∧ ∀ x ∈ S, ‖x‖ = 1 → C.H x ≤ C.H e

theorem Maximal.bound (hm : C.Maximal S e) (x : V) (hx : x ∈ S) :
    C.H x ≤ C.H e * ‖x‖ ^ 4 := by
  by_cases h : x = 0
  · simp [h,H]
  have hn := norm_pos_iff.mpr h
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hn.ne']
  have he := hm.2.2 _ ((S.restrictScalars ℝ).smul_mem ‖x‖⁻¹ hx) hu
  rw [C.H_smul,inv_pow,← div_eq_inv_mul] at he
  exact (div_le_iff₀ (by positivity)).mp he

theorem Maximal.variation (hm : C.Maximal S e) (y : V) (hy : y ∈ S) :
    ⟪C.op (I • e) e e,I • y⟫_ℝ = C.H e * ⟪e,y⟫_ℝ := by
  have h : HasDerivAt (fun t : ℝ => e + t • y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add e
  have ht : IsLocalMax (fun t : ℝ => C.H (e+t • y) -
      C.H e * ⟪e+t • y,e+t • y⟫_ℝ ^ 2) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have hu := hm.bound (e+t • y) (S.add_mem hm.1 ((S.restrictScalars ℝ).smul_mem _ hy))
    simp only [zero_smul,add_zero,real_inner_self_eq_norm_sq,hm.2.1]
    linarith
  have hd := ht.hasDerivAt_eq_zero ((C.variation e y).sub
    (((h.inner ℝ h).pow 2).const_mul (C.H e)))
  simp only [zero_smul,add_zero,real_inner_self_eq_norm_sq,hm.2.1,real_inner_comm e y] at hd
  norm_num at hd
  linarith

theorem Maximal.disk (hm : C.Maximal S e) (ht : C.op (I • e) e e ∈ S) : C.Disk e (C.H e) := by
  let x := C.op (I • e) e e - C.H e • I • e
  have hx : x ∈ S := S.sub_mem ht ((S.restrictScalars ℝ).smul_mem _ (S.smul_mem I hm.1))
  have h := hm.variation (-(I • x)) (S.neg_mem (S.smul_mem I hx))
  rw [smul_neg,smul_smul,I_mul_I,neg_one_smul,neg_neg,inner_neg_right,← rotate_left] at h
  have h₀ : ⟪x,x⟫_ℝ = 0 := by
    change ⟪C.op (I • e) e e - C.H e • I • e,x⟫_ℝ = 0
    rw [inner_sub_left,real_inner_smul_left,h,sub_self]
  exact sub_eq_zero.mp (show x = 0 from inner_self_eq_zero.mp h₀)

set_option maxHeartbeats 900000 in
theorem cross_formula {w : V} (hw : C.op w e = 0)
    (hx : C.op (I • w) e e = k • I • w) (hu : ‖w‖ = 1) :
    C.H (e+w) + C.H (e-w) = 2 * C.H e + 2 * C.H w + 12 * k := by
  have hv : C.op (I • e) e w = k • I • w := by
    rw [C.bianchi _ e w,C.skew_op e w,hw,C.op_I e w,hx]
    simp
  have hr : C.op (I • w) w e = C.op (I • w) e w := by
    rw [C.bianchi _ w e,hw]
    simp
  have ha : ⟪C.op (I • w) e w,I • e⟫_ℝ = k := by
    rw [C.rotated_symm,hx,real_inner_smul_left,real_inner_self_eq_norm_sq,unit_I hu]
    ring
  unfold H
  simp only [smul_add,smul_sub,map_add,map_sub,add_apply,
    sub_apply,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    C.op_I e w,hr,hv,hx,ha,real_inner_smul_left,real_inner_self_eq_norm_sq,unit_I hu]
  ring

theorem Maximal.no_second (hm : C.Maximal S e) (hn : C.Nonpositive)
    (hd : C.Disk e (C.H e)) (hp : 0 < C.H e) {x : V}
    (hx : C.op x e e = C.H e • x) (hu : ‖x‖ = 1) (hs : x ∈ S) :
    ⟪x,I • e⟫_ℝ ≠ 0 := by
  intro ho
  let w := I • x
  have hw : C.op w e = 0 := hd.eigen_rotate hp hx
  have h₁ : ⟪e,w⟫_ℝ = 0 := by
    rw [real_inner_comm,show w = I • x from rfl,rotate_left,ho,neg_zero]
  have h₂ : C.op (I • w) e e = C.H e • I • w := by
    rw [show w = I • x from rfl,smul_smul,I_mul_I,neg_one_smul,map_neg,
      neg_apply,neg_apply,hx,smul_neg]
  have h₃ := cross_formula hw h₂ (unit_I hu)
  have h₄ := hm.bound _ (S.add_mem hm.1 (S.smul_mem I hs))
  have h₅ := hm.bound _ (S.sub_mem hm.1 (S.smul_mem I hs))
  have hw' : ‖w‖ = 1 := unit_I hu
  change C.H (e + w) ≤ _ * ‖e + w‖ ^ 4 at h₄
  change C.H (e - w) ≤ _ * ‖e - w‖ ^ 4 at h₅
  rw [show (4:ℕ) = 2 * 2 from rfl,pow_mul,norm_add_sq_real,hm.2.1,h₁,hw'] at h₄
  rw [show (4:ℕ) = 2 * 2 from rfl,pow_mul,norm_sub_sq_real,hm.2.1,h₁,hw'] at h₅
  have h₆ : 0 ≤ C.H w := hn _ _
  linarith

theorem Maximal.primitive (hm : C.Maximal S e) (hn : C.Nonpositive)
    (hp : 0 < C.H e) (ht : C.op (I • e) e e ∈ S)
    (hs : ∀ x, C.op x e e = C.H e • x → x ∈ S) : C.Primitive e (C.H e) := by
  have hd := hm.disk ht
  refine ⟨hm.2.1,hp,hd,fun x hx => ?_⟩
  let t := ⟪x,I • e⟫_ℝ
  let y := x - t • I • e
  have hy : C.op y e e = C.H e • y := by
    unfold y
    rw [map_sub,sub_apply,sub_apply,map_smul _ t,smul_apply,smul_apply,hx,
      show C.op (I • e) e e = _ from hd,smul_sub,smul_comm t (C.H e)]
  have ho : ⟪y,I • e⟫_ℝ = 0 := by
    unfold y
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit_I hm.2.1]
    unfold t
    ring
  refine ⟨t,sub_eq_zero.mp (show y = 0 from ?_)⟩
  by_contra h
  have h₀ := norm_pos_iff.mpr h
  have hu : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ h₀.ne']
  have hv : C.op (‖y‖⁻¹ • y) e e = C.H e • ‖y‖⁻¹ • y := by
    rw [map_smul _ ‖y‖⁻¹,smul_apply,smul_apply,hy,smul_comm ‖y‖⁻¹ (C.H e)]
  exact hm.no_second hn hd hp hv hu (hs _ hv) (by rw [real_inner_smul_left,ho,mul_zero])

end

section
variable (C : SymmetricCurvature T)
/-!
## Successive centralizers of primitive disks

A maximal-curvature disk in a centralizer is primitive in the ambient
space. A Jacobi eigenvector must commute with the earlier axes, by
invariance of its eigenspace and nonpositivity of real curvature.
-/

/-- Simultaneous complex centralizer of any family of vectors. -/
def central (A : Set V) : Submodule ℂ V where
  carrier := {x | ∀ a ∈ A, C.op x a = 0 ∧ C.op (I • x) a = 0}
  add_mem' := by
    intro x y hx hy a ha
    simp only [smul_add,map_add,add_apply,(hx a ha).1,(hx a ha).2,
      (hy a ha).1,(hy a ha).2,add_zero,true_and]
  zero_mem' := by simp
  smul_mem' := by
    intro z x hx a ha
    obtain ⟨h₁,h₂⟩ := hx a ha
    have key (w : ℂ) : C.op (w • x) a = 0 := by
      rw [← Complex.re_add_im w,add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul,
        map_add,add_apply,map_smul _ w.re,map_smul _ w.im,smul_apply,smul_apply,
        h₁,h₂,smul_zero,smul_zero,add_zero]
    rw [smul_smul]
    exact ⟨key _,key _⟩

theorem bisectional (e x : V) :
    ⟪C.op (I • e) e x,I • x⟫_ℝ =
      ⟪C.op (I • x) e e,I • x⟫_ℝ + ⟪C.op x e e,x⟫_ℝ := by
  rw [C.bianchi _ e x,C.op_I e x,C.skew_op e x,neg_apply,
    C.complex,sub_neg_eq_add,inner_add_left,rotate]

theorem central_closed (A : Set V) {x y z : V} (hx : x ∈ C.central A)
    (hy : y ∈ C.central A) (hz : z ∈ C.central A) : C.op x y z ∈ C.central A := by
  intro a ha
  have ht : C.op x y a = 0 := by
    rw [C.bianchi,(hx a ha).1,(hy a ha).1]
    simp
  have aux {u : V} (hu : C.op u a = 0) : C.op (C.op x y u) a = 0 := by
    ext v
    have h := C.parallel x y u a v
    rw [ht,hu] at h
    simpa using h.symm
  rw [← C.complex]
  exact ⟨aux (hz a ha).1,aux (hz a ha).2⟩

variable {C} {e x : V} {A : Set V} {k : ℝ}

theorem vanish (C : SymmetricCurvature T) {v w : V}
    (h : ⟪C.op v w w,v⟫_ℝ = 0) : C.op v w = 0 := by
  apply C.flat
  change ⟪w,C.op v w v⟫_ℝ = 0
  rw [real_inner_comm,C.skew_real,h,neg_zero]

theorem Disk.central_membership (hd : C.Disk e k) (hn : C.Nonpositive) (hk : 0 < k)
    (he : e ∈ C.central A) (hx : C.op x e e = k • x) : x ∈ C.central A := by
  intro a ha
  have h₀ : C.op (I • a) a e = 0 := by
    rw [C.bianchi,C.op_I e a |>.symm,C.skew_op a e,(he a ha).1,(he a ha).2]
    simp
  have h₁ : C.op (C.op (I • a) a x) e e = k • C.op (I • a) a x := by
    have h := C.parallel (I • a) a x e e
    rw [hx,h₀,map_smul _ k] at h
    simpa using h.symm
  have h₂ := hd.eigen_orthogonal hk hx h₁
  rw [real_inner_comm,C.bisectional] at h₂
  have h₃ := hn (I • x) a
  have h₄ := hn x a
  exact ⟨C.vanish (by linarith),C.vanish (by linarith)⟩

theorem rotation_zero (h₀ : C.op x e = 0) (h₁ : C.op (I • x) e = 0) :
    C.op (I • e) e x = 0 := by
  rw [C.bianchi,C.op_I e x,C.skew_op e x,h₀,h₁]
  simp

theorem Disk.orthogonal (hd : C.Disk e k) (hk : 0 < k) (h₀ : C.op x e = 0)
    (h₁ : C.op (I • x) e = 0) : ⟪x,e⟫_ℂ = 0 := by
  have h := rotation_zero h₀ h₁
  have ht : ⟪I • e,x⟫_ℝ = 0 := by
    have h' := C.skew_real (I • e) e e x
    rw [show C.op (I • e) e e = _ from hd,h,real_inner_smul_left,inner_zero_left,neg_zero] at h'
    exact (mul_eq_zero.mp h').resolve_left hk.ne'
  have hu : ⟪x,e⟫_ℝ = 0 := by
    have h' := C.skew_real (I • e) e e (I • x)
    rw [show C.op (I • e) e e = _ from hd,C.complex,h,smul_zero,
      real_inner_smul_left,rotate,inner_zero_left,neg_zero,real_inner_comm x e] at h'
    exact (mul_eq_zero.mp h').resolve_left hk.ne'
  apply Complex.ext
  · exact hu
  · rw [real_inner_comm] at ht
    change (⟪x,I • e⟫_ℂ).re = 0 at ht
    rw [inner_smul_right,I_mul_re] at ht
    exact neg_eq_zero.mp ht

theorem Primitive.coefficient (he : C.Primitive e k) {l : ℝ} (hx : C.Primitive x l)
    (hc : C.op x e = 0) (ht : ⟪x,e⟫_ℝ ≠ 0) : l = ⟪x,e⟫_ℝ ^ 2 * k := by
  let t := ⟪x,e⟫_ℝ
  let w := x - t • e
  have h₀ : C.op w e = 0 := by
    unfold w
    rw [map_sub,sub_apply,map_smul _ t,smul_apply,hc,C.op_self,smul_zero,sub_zero]
  have h₁ := he.central_orth h₀ (by
    rw [show w = x - t • e from rfl,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he.1]
    unfold t
    ring)
  have hw := rotation_zero h₀ h₁
  have hm : C.op (I • e) x x = (t^2 * k) • I • e := by
    have ht' : x = w + t • e := (sub_add_cancel x (t • e)).symm
    rw [ht',map_add (C.op (I • e)),add_apply,C.op_I e w,h₁,zero_apply,zero_add,map_smul _ t,smul_apply,
      map_add,hw,zero_add,map_smul _ t,show C.op (I • e) e e = _ from he.2.2.1,
      smul_smul,smul_smul,pow_two]
  have h := C.jacobi_symm x (I • x) (I • e)
  rw [show C.op (I • x) x x = _ from hx.2.2.1,hm,real_inner_smul_left,
    real_inner_smul_left,rotate,rotate,real_inner_comm x e] at h
  exact mul_right_cancel₀ ht h

theorem Primitive.equal (he : C.Primitive e k) {l : ℝ} (hx : C.Primitive x l)
    (hc : C.op x e = 0) (ht : ⟪x,e⟫_ℝ ≠ 0) : l = k := by
  have h := he.coefficient hx hc ht
  have h' := hx.coefficient he (by rw [C.skew_op,hc,neg_zero]) (by rwa [real_inner_comm])
  rw [real_inner_comm] at h'
  have hh : l ^ 2 = k ^ 2 := by
    linear_combination l * h - k * h'
  nlinarith [he.2.1,hx.2.1]

end
end NonlinearBKNMorphism.ChernLu.Normal.SymmetricCurvature
