import NonlinearBKNMorphism.Geometry.HarmonicMetrics.ConjugationStableDirections
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.CasimirContraction
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.FiniteExpInvariant
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.EngelDirections
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.FixedLift

/-!
For the use of Donaldson–Corlette in Proposition 5.22 (Li–Sheng,
lines 2029–2048), we prove fixed-class lifting directly in the faithful
algebraic coordinates of Definition 5.20. No connectedness assumption or
identification of intrinsic and affine regular functions is needed.
-/

noncomputable section
open NormedSpace Module LinearMap
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.HarmonicMetrics.ExpTwist
open private exp_nilpoly from NonlinearBKNMorphism.Geometry.HarmonicMetrics.MatrixJordanTwist

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.AlgebraicTangents

set_option maxHeartbeats 2400000
variable {R : ReductiveGroup}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable (T : R.Points →* Module.End ℂ V)

theorem DualDirection.zero_of_nilpotent {D E : Operator V}
    (h : DualDirection D E) (hn : IsNilpotent D.toLinearMap) : E = 0 := by
  let _ : CompleteSpace (Operator V) := FiniteDimensional.completeSpace ℂ _
  have he : (fun t : ℂ => exp (t • E)) = fun _ => 1 := by
    funext t
    apply ContinuousLinearMap.ext
    intro v
    rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro l
    rw [map_sub,sub_eq_zero]
    have hn' : IsNilpotent D := (IsNilpotent.map_iff forgetNorm.injective).mp hn
    obtain ⟨p,hp,hpn⟩ := exp_nilpoly D hn' l v
    have e := (h.1 l v).add ((twist_const (-1)).mul (twist_eval p))
    have hz := e.zero (fun t => by simp [hpn]) t
    change l (exp (t • E) v) = l v
    simpa only [hp,neg_one_mul,← sub_eq_add_neg,sub_eq_zero] using hz
  have hd := hasDerivAt_exp_smul_const E (0 : ℂ)
  rw [he,zero_smul ℂ E,exp_zero,one_mul] at hd
  exact hd.unique (hasDerivAt_const _ _)

def leftEnd : Pair R V →ₐ[ℂ] Module.End ℂ (vector R.n) where
  toFun Z := Z.1.toLinearMap
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def rightEnd : Pair R V →ₐ[ℂ] Module.End ℂ V where
  toFun Z := Z.2.toLinearMap
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

section Forms
variable {A : Type*} [Ring A] [Algebra ℂ A]
    {W : Type*} [AddCommGroup W] [Module ℂ W]

def trForm (p : A →ₐ[ℂ] Module.End ℂ W) : LinearMap.BilinForm ℂ A :=
  LinearMap.mk₂ ℂ (fun x y => trace ℂ W (p x * p y))
    (by intros; rw [map_add,add_mul,map_add])
    (by intros; rw [map_smul,smul_mul_assoc,map_smul])
    (by intros; rw [map_add,mul_add,map_add])
    (by intros; rw [map_smul,mul_smul_comm,map_smul])

theorem trForm_comm (p : A →ₐ[ℂ] Module.End ℂ W) (x y : A) :
    trForm p x y = trForm p y x := trace_mul_comm ℂ _ _

theorem trForm_refl (p : A →ₐ[ℂ] Module.End ℂ W) : (trForm p).IsRefl :=
  fun x y h => (trForm_comm p y x).trans h

theorem trForm_swap (p : A →ₐ[ℂ] Module.End ℂ W) (g h x y : A) :
    trForm p (h*x*g) y = trForm p x (g*y*h) := by
  change trace ℂ W (p (h*x*g) * p y) = trace ℂ W (p x * p (g*y*h))
  simp only [map_mul,mul_assoc]
  rw [trace_mul_comm ℂ (p h),mul_assoc,mul_assoc]

end Forms

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem Stable.orth {M : Submodule ℂ (Pair R V)} (hm : Stable T M)
    (p : Pair R V →ₐ[ℂ] Module.End ℂ W) :
    Stable T ((trForm p).orthogonal M) := by
  intro g Z hZ X hX
  have hy := hm g⁻¹ X hX
  rw [inv_inv] at hy
  change trForm p X (eval T g * Z * eval T g⁻¹) = 0
  rw [← trForm_swap]
  exact hZ _ hy

theorem Stable.inf {M N : Submodule ℂ (Pair R V)} (hm : Stable T M) (hn : Stable T N) :
    Stable T (M ⊓ N) :=
  fun g Z hZ => ⟨hm g Z hZ.1,hn g Z hZ.2⟩

def invisible (T : R.Points →* Module.End ℂ V) : Submodule ℂ (Pair R V) :=
  lie T ⊓ LinearMap.ker (LinearMap.snd ℂ _ _)

def active (T : R.Points →* Module.End ℂ V) : Submodule ℂ (Pair R V) :=
  lie T ⊓ (trForm leftEnd).orthogonal (invisible T)

theorem stable_invisible (ht : Regular T) : Stable T (invisible T) := by
  intro g Z hZ
  refine ⟨stable_lie T ht g Z hZ.1,?_⟩
  change (eval T g).2 * Z.2 * (eval T g⁻¹).2 = 0
  rw [show Z.2 = 0 from hZ.2,mul_zero,zero_mul]

theorem stable_active (ht : Regular T) : Stable T (active T) :=
  Stable.inf T (stable_lie T ht) (Stable.orth T (stable_invisible T ht) leftEnd)

/-- Existence of the two simultaneous dual directions in the tangent of
the graph. -/
theorem joint_dual (ht : Regular T) (Z : Pair R V) (hz : Z ∈ lie T) :
    ∃ Y ∈ lie T, DualDirection Z.1 Y.1 ∧ DualDirection Z.2 Y.2 := by
  obtain ⟨X,hX⟩ := exp_twist Z.1
  obtain ⟨D,hD⟩ := exp_twist Z.2
  have ht' := (lie_iff T ht Z.1 Z.2).mp hz
  exact ⟨(X,D),(lie_iff T ht X D).mpr (ht'.dual T ht hX hD),hX,hD⟩

omit [FiniteDimensional ℂ V] in
theorem trForm_left_apply (X Y : Pair R V) :
    trForm leftEnd X Y = trace ℂ (vector R.n) (X.1.toLinearMap * Y.1.toLinearMap) := rfl

omit [FiniteDimensional ℂ V] in
theorem trForm_right_apply (X Y : Pair R V) :
    trForm rightEnd X Y = trace ℂ V (X.2.toLinearMap * Y.2.toLinearMap) := rfl

theorem invisible_nil (ht : Regular T) (Z : Pair R V)
    (hz : Z ∈ invisible T ⊓ (trForm leftEnd).orthogonal (invisible T)) :
    IsNilpotent Z.1.toLinearMap := by
  obtain ⟨Y,hy,hx,hd⟩ := joint_dual T ht Z hz.1.1
  have hy' : Y ∈ invisible T := ⟨hy,hd.zero_of_nilpotent (by
    have h0 : Z.2 = 0 := hz.1.2
    rw [h0]
    exact IsNilpotent.zero)⟩
  apply hx.2
  rw [← trForm_left_apply Z Y,trForm_comm]
  exact hz.2 Y hy'

theorem active_nil (ht : Regular T)
    (hK : IsCompl (invisible T) ((trForm leftEnd).orthogonal (invisible T)))
    (Z : Pair R V) (hz : Z ∈ active T ⊓ (trForm rightEnd).orthogonal (active T)) :
    IsNilpotent Z.1.toLinearMap := by
  obtain ⟨Y,hy,hx,hd⟩ := joint_dual T ht Z hz.1.1
  have hy' : Y ∈ invisible T ⊔ (trForm leftEnd).orthogonal (invisible T) := by
    rw [hK.sup_eq_top]
    trivial
  obtain ⟨A,hA,B,hB,eq⟩ := Submodule.mem_sup.mp hy'
  have hb : B ∈ active T := by
    refine ⟨?_,hB⟩
    rw [show B = Y - A from by rw [← eq,add_sub_cancel_left]]
    exact (lie T).sub_mem hy hA.1
  have e : Y.2 = B.2 := by
    rw [← eq,Prod.snd_add,show A.2 = 0 from hA.2,zero_add]
  have hn : IsNilpotent Z.2.toLinearMap := by
    apply hd.2
    rw [e]
    rw [← trForm_right_apply Z B,trForm_comm]
    exact hz.2 B hb
  have hyK : Y ∈ invisible T := ⟨hy,hd.zero_of_nilpotent hn⟩
  apply hx.2
  rw [← trForm_left_apply Z Y,trForm_comm]
  exact hz.1.2 Y hyK

end ComplexFiberBundle.Geometry.HarmonicMetrics.AlgebraicTangents
end


noncomputable section
open NormedSpace Module LinearMap
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.HarmonicMetrics.ExpTwist
open ComplexFiberBundle.Geometry.HarmonicMetrics.MatrixAtlas
open private prod_exp from NonlinearBKNMorphism.Geometry.HarmonicMetrics.GraphMatrixTangent

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.AlgebraicTangents

set_option maxHeartbeats 2400000
variable {R : ReductiveGroup}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable (T : R.Points →* Module.End ℂ V)

private def conjugate {M : Submodule ℂ (Pair R V)} (hm : Stable T M) (g : R.Points) :
    M →ₗ[ℂ] M where
  toFun x := ⟨eval T g * x.val * eval T g⁻¹,hm g _ x.property⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [Submodule.coe_add,mul_add,add_mul]
  map_smul' a x := by
    apply Subtype.ext
    simp only [Submodule.coe_smul,mul_smul_comm,smul_mul_assoc,RingHom.id_apply]

private lemma conjugate_inv {M : Submodule ℂ (Pair R V)} (hm : Stable T M) (g : R.Points)
    (x : M) : conjugate T hm g⁻¹ (conjugate T hm g x) = x := by
  apply Subtype.ext
  change eval T g⁻¹ * (eval T g * x.val * eval T g⁻¹) * eval T g⁻¹⁻¹ = x.val
  rw [inv_inv, ← mul_assoc,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul,
    mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]

private def onStable {M : Submodule ℂ (Pair R V)} (hm : Stable T M) (g : R.Points) :
    M ≃ₗ[ℂ] M :=
  LinearEquiv.ofLinearMap (conjugate T hm g) (conjugate T hm g⁻¹)
    (by ext x : 1; exact (by simpa using conjugate_inv T hm g⁻¹ x))
    (by ext x : 1; exact conjugate_inv T hm g x)

theorem finite_of_invisible (ht : Regular T) (h : lie T ≤ invisible T) : (Set.range T).Finite := by
  have hi : Function.Injective (graph T) :=
    fun _ _ he => R.rep_injective (congrArg Prod.fst he)
  apply finite_rep_of_regular_exp_invariant R (graph T) hi (graph_closed T ht) T ht
  intro k x hx
  have hz : x.val.2 = 0 := (h (project_velocity T ht x)).2
  change graph T k = exp (x.val.1,x.val.2) at hx
  rw [prod_exp,hz,exp_zero] at hx
  apply forgetNorm.symm.injective
  rw [map_one]
  exact congrArg Prod.snd hx

theorem finite_or_casimir (ht : Regular T)
    (hk : IsCompl (invisible T) ((trForm leftEnd).orthogonal (invisible T)))
    (hb : ((trForm rightEnd).restrict (active T)).Nondegenerate)
    (N : Submodule ℂ V) (hn : ∀ g : R.Points, ∀ v : V, T g v - v ∈ N) :
    (Set.range T).Finite ∨
      ∃ C : Module.End ℂ V, trace ℂ V C ≠ 0 ∧
        (∀ g, T g * C = C * T g) ∧ (∀ v, C v ∈ N) := by
  by_cases h : active T = ⊥
  · left
    apply finite_of_invisible T ht
    intro Z hz
    have hall : Z ∈ invisible T ⊔ (trForm leftEnd).orthogonal (invisible T) := by
      rw [hk.sup_eq_top]
      trivial
    obtain ⟨A,hA,B,hB,eq⟩ := Submodule.mem_sup.mp hall
    have hb' : B ∈ lie T := by
      rw [show B = Z - A from by rw [← eq,add_sub_cancel_left]]
      exact (lie T).sub_mem hz hA.1
    have h0 : B ∈ active T := ⟨hb',hB⟩
    rw [h,Submodule.mem_bot] at h0
    rw [← eq,h0,add_zero]
    exact hA
  right
  let M := active T
  let p : M →ₗ[ℂ] Module.End ℂ V := rightEnd.toLinearMap.comp M.subtype
  let B : LinearMap.BilinForm ℂ M := (trForm rightEnd).restrict M
  let C := casimir p B hb
  have hm := stable_active T ht
  refine ⟨C,?_,?_,?_⟩
  · unfold C
    rw [trace_casimir p B hb (fun _ _ => rfl)]
    let _ : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr h
    exact_mod_cast (Nat.ne_of_gt (Module.finrank_pos (R := ℂ) (M := M)))
  · intro g
    apply casimir_intertwine p B hb (onStable T hm g)
    · intro X Y
      change trForm rightEnd (eval T g * X.val * eval T g⁻¹)
        (eval T g * Y.val * eval T g⁻¹) = trForm rightEnd X.val Y.val
      rw [trForm_swap,← mul_assoc,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul,
        mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
    · intro X
      change T g * X.val.2.toLinearMap =
        (T g * X.val.2.toLinearMap * T g⁻¹) * T g
      rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
  · exact casimir_mem p B hb N (fun X v => action_range T ht N hn X.val X.property.1 v)

end ComplexFiberBundle.Geometry.HarmonicMetrics.AlgebraicTangents
end


noncomputable section
open NormedSpace Module LinearMap
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.HarmonicMetrics.ExpTwist

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.AlgebraicTangents

set_option maxHeartbeats 2400000
variable {R : ReductiveGroup}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable (T : R.Points →* Module.End ℂ V)

local instance (n : ℕ) : LieRing (Module.End ℂ (Fin n → ℂ)) := LieRing.ofAssociativeRing

theorem nil_stable_zero (ht : Regular T) (M : Submodule ℂ (Pair R V))
    (hl : M ≤ lie T) (hm : Stable T M)
    (hn : ∀ Z ∈ M, IsNilpotent Z.1.toLinearMap) : M = ⊥ := by
  let J : LieSubalgebra ℂ (Module.End ℂ (vector R.n)) :=
    { toSubmodule := M.map leftEnd.toLinearMap
      lie_mem' := by
        rintro _ _ ⟨X,hX,rfl⟩ ⟨Y,hY,rfl⟩
        exact ⟨X*Y-Y*X,Stable.lie_closed T ht hm (hl hX) hY,rfl⟩ }
  have hnil : ∀ x ∈ J, IsNilpotent x := by
    rintro _ ⟨X,hX,rfl⟩
    exact hn _ hX
  have hs : ∀ g : R.Points, ∀ x ∈ J, g.val.val * x * (g⁻¹).val.val ∈ J := by
    rintro g _ ⟨X,hX,rfl⟩
    exact ⟨_,hm g X hX,rfl⟩
  have he : ∀ x ∈ J, ∀ t : ℂ, ∃ g : R.Points, g.val.val =
      (exp (t • LinearMap.toContinuousLinearMap x)).toLinearMap := by
    rintro _ ⟨X,hX,rfl⟩ t
    obtain ⟨g,hg,_⟩ := (lie_iff T ht X.1 X.2).mp (hl hX) t
    exact ⟨g,congrArg Units.val hg.symm⟩
  have hz := nil_dirs_zero R J hnil hs he
  apply M.eq_bot_iff.mpr
  intro Z hZ
  apply first_faithful T ht Z (hl hZ)
  apply forgetNorm.injective
  rw [map_zero]
  exact hz (leftEnd Z) ⟨Z,hZ,rfl⟩

private theorem compl_aux {A : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (B : LinearMap.BilinForm ℂ A) (hr : B.IsRefl) (M : Submodule ℂ A)
    (h : M ⊓ B.orthogonal M = ⊥) : IsCompl M (B.orthogonal M) :=
  (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (W := M) hr).mpr
    (disjoint_iff.mpr h)

private theorem nondeg_aux {A : Type*} [AddCommGroup A] [Module ℂ A]
    (B : LinearMap.BilinForm ℂ A) (hr : B.IsRefl) (M : Submodule ℂ A)
    (h : M ⊓ B.orthogonal M = ⊥) : (B.restrict M).Nondegenerate :=
  B.nondegenerate_restrict_of_disjoint_orthogonal hr (disjoint_iff.mpr h)

theorem invisible_compl (ht : Regular T) :
    IsCompl (invisible T) ((trForm leftEnd).orthogonal (invisible T)) := by
  let p := leftEnd (R := R) (V := V)
  let M := invisible T ⊓ (trForm p).orthogonal (invisible T)
  have hm : Stable T M := Stable.inf T (stable_invisible T ht)
    (Stable.orth T (stable_invisible T ht) p)
  have hL : M ≤ lie T := inf_le_left.trans inf_le_left
  have h0 := nil_stable_zero T ht M hL hm (invisible_nil T ht)
  exact compl_aux (trForm p) (trForm_refl p) (invisible T) h0

theorem active_nondeg (ht : Regular T) :
    ((trForm rightEnd).restrict (active T)).Nondegenerate := by
  let p := rightEnd (R := R) (V := V)
  let M := active T ⊓ (trForm p).orthogonal (active T)
  have hm : Stable T M := Stable.inf T (stable_active T ht)
    (Stable.orth T (stable_active T ht) p)
  have hL : M ≤ lie T := inf_le_left.trans inf_le_left
  have h0 := nil_stable_zero T ht M hL hm
    (active_nil T ht (invisible_compl T ht))
  exact nondeg_aux (trForm p) (trForm_refl p) (active T) h0

theorem regular_dichotomy (ht : Regular T)
    (N : Submodule ℂ V) (hn : ∀ g : R.Points, ∀ v : V, T g v - v ∈ N) :
    (Set.range T).Finite ∨
      ∃ C : Module.End ℂ V, trace ℂ V C ≠ 0 ∧
        (∀ g, T g * C = C * T g) ∧ (∀ v, C v ∈ N) := by
  exact finite_or_casimir T ht (invisible_compl T ht) (active_nondeg T ht) N hn

end ComplexFiberBundle.Geometry.HarmonicMetrics.AlgebraicTangents
end


noncomputable section
open Module
open NzLean.NonlinearHarmonicMetrics.Definition520

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.AlgebraicTangents

variable {R : ReductiveGroup}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable (T : R.Points →* Module.End ℂ V)

omit [FiniteDimensional ℂ V] in
/-- Every invariant subspace of a regular representation has regular
coefficients, by extension of each linear functional. -/
theorem regular_subrepresentation (ht : Regular T) (U : Submodule ℂ V)
    (S : R.Points →* Module.End ℂ U) (hs : ∀ g u, (S g u : V) = T g u) :
    Regular S := by
  intro l u
  obtain ⟨f,hf⟩ := LinearMap.exists_extend l
  obtain ⟨P,hP⟩ := ht f u.val
  refine ⟨P,fun g => ?_⟩
  rw [hP,← hs]
  exact LinearMap.congr_fun hf (S g u)

/-- Fixed representatives in a quotient of any finite-dimensional regular
representation of a complex matrix group with trivial unipotent radical.
The group need not be connected. -/
theorem regular_fixed_lift (ht : Regular T) (v : V) (N : Submodule ℂ V)
    (stable : ∀ g, ∀ w ∈ N, T g w ∈ N) (fixed : ∀ g, T g v - v ∈ N) :
    ∃ w, w - v ∈ N ∧ ∀ g, T g w = w := by
  apply fixed_lift T v N stable fixed
  intro U S hs
  exact regular_dichotomy S (regular_subrepresentation T ht U S hs)

end ComplexFiberBundle.Geometry.HarmonicMetrics.AlgebraicTangents
end
