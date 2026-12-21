import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# The kernel of projective collinearity constraints

An endomorphism carries a prescribed family of nonzero vectors to the
prescribed projective points precisely when the two-row minors vanish
and the images do not vanish. If a projective equivalence exists,
postcomposition by it identifies the full spaces of solutions of the
linear constraints, including the singular solutions.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

variable {X : Type*} {J : Type} [Fintype J]
local notation "E" => J → ℂ
local notation "W" => (J → ℂ) →L[ℂ] (J → ℂ)

/-- A minor testing collinearity at one point and two coordinate indices. -/
def crossTest (v w : X → E) (i : X × J × J) : W →L[ℂ] ℂ :=
  let e : W →L[ℂ] E := ContinuousLinearMap.apply ℂ (J → ℂ) (v i.1)
  let a (j : J) : W →L[ℂ] ℂ := (ContinuousLinearMap.proj j).comp e
  (a i.2.1).smulRight (w i.1 i.2.2) - (a i.2.2).smulRight (w i.1 i.2.1)

theorem crossTest_apply (v w : X → E) (i : X × J × J) (M : W) :
    crossTest v w i M =
      M (v i.1) i.2.1 * w i.1 i.2.2 - M (v i.1) i.2.2 * w i.1 i.2.1 := rfl

/-- The simultaneous kernel of all the minor tests. -/
def crossKernel (v w : X → E) : Submodule ℂ W :=
  ⨅ i, LinearMap.ker (crossTest v w i).toLinearMap

theorem mem_crossKernel (v w : X → E) (M : W) :
    M ∈ crossKernel v w ↔ ∀ i, crossTest v w i M = 0 := by
  rw [crossKernel,Submodule.mem_iInf]
  rfl

/-- For nonzero target lifts the kernel detects scalar multiples.
Allowing simultaneous zeros makes the dimension comparison independent
of any nonvanishing hypothesis. -/
theorem mem_crossKernel_iff (v w : X → E) (M : W) (hz : ∀ y, w y = 0 → v y = 0) :
    M ∈ crossKernel v w ↔ ∀ y, ∃ a : ℂ, M (v y) = a • w y := by
  rw [mem_crossKernel]
  constructor
  · intro h y
    by_cases hw : w y = 0
    · exact ⟨0,by rw [hz y hw,map_zero,zero_smul]⟩
    obtain ⟨j,hj⟩ : ∃ j, w y j ≠ 0 := by
      by_contra! h'
      exact hw (funext h')
    refine ⟨M (v y) j / w y j, ?_⟩
    funext i
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
    exact (eq_div_iff hj).mpr (sub_eq_zero.mp (h (y,i,j)))
  · rintro h ⟨y,i,j⟩
    obtain ⟨a,ha⟩ := h y
    change M (v y) i * w y j - M (v y) j * w y i = 0
    rw [ha,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_right_comm,sub_self]

/-- The linear constraints recover a projective map whenever the chosen
operator is invertible and the input and output lifts are nonzero. -/
theorem matrix_of_cross (v w : X → E) (M : W)
    (hv : ∀ y, v y ≠ 0) (hw : ∀ y, w y ≠ 0) (hm : Function.Bijective M)
    (h : ∀ i, crossTest v w i M = 0) :
    ∀ y, ∃ a : ℂ, a ≠ 0 ∧ M (v y) = a • w y := by
  have hM := (mem_crossKernel v w M).mpr h
  intro y
  obtain ⟨a,ha⟩ := (mem_crossKernel_iff v w M (fun x e => (hw x e).elim)).mp hM y
  refine ⟨a,?_,ha⟩
  intro he
  rw [he,zero_smul] at ha
  exact hv y (hm.injective (ha.trans (map_zero M).symm))

/-- Left composition with a projective equivalence transports the whole
kernel of the self-collinearity equations. -/
def crossEquiv (v w : X → E) (R : (J → ℂ) ≃ₗ[ℂ] (J → ℂ))
    (h : ∀ y, ∃ a : ℂ, a ≠ 0 ∧ R (v y) = a • w y) :
    crossKernel v v ≃ₗ[ℂ] crossKernel v w := by
  let e : W ≃ₗ[ℂ] W :=
    ((1 : (J → ℂ) ≃L[ℂ] (J → ℂ)).arrowCongr R.toContinuousLinearEquiv).toLinearEquiv
  have hz (y : X) (hy : w y = 0) : v y = 0 := by
    obtain ⟨a,_,ha⟩ := h y
    apply R.injective
    rw [ha,hy,smul_zero,map_zero]
  have he (M : W) : M ∈ crossKernel v v ↔ e M ∈ crossKernel v w := by
    rw [mem_crossKernel_iff v v M (fun _ => id),mem_crossKernel_iff v w (e M) hz]
    constructor
    · intro hM y
      obtain ⟨a,_,ha⟩ := h y
      obtain ⟨b,hb⟩ := hM y
      refine ⟨b * a,?_⟩
      change R (M (v y)) = _
      rw [hb,map_smul,ha,mul_smul]
    · intro hM y
      obtain ⟨a,ha,heq⟩ := h y
      obtain ⟨b,hb⟩ := hM y
      change R (M (v y)) = b • w y at hb
      refine ⟨b / a,R.injective ?_⟩
      rw [hb,map_smul,heq,← mul_smul,div_mul_cancel₀ _ ha]
  refine e.ofSubmodules _ _ ?_
  apply Submodule.ext
  intro M
  rw [Submodule.mem_map_equiv,he,e.apply_symm_apply]

theorem cross_finrank (v w : X → E) (R : (J → ℂ) ≃ₗ[ℂ] (J → ℂ))
    (h : ∀ y, ∃ a : ℂ, a ≠ 0 ∧ R (v y) = a • w y) :
    Module.finrank ℂ (crossKernel v w) = Module.finrank ℂ (crossKernel v v) :=
  (crossEquiv v w R h).symm.finrank_eq

end NonlinearBKNMorphism.ProjectiveMonodromy
