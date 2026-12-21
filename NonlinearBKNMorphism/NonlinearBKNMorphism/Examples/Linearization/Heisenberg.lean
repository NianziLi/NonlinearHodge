import NonlinearBKNMorphism.Algebra.LieTheory.HamiltonianIdentity
import Mathlib.Tactic.FinCases

/-!
# A nonzero test of the bracket and norm conventions

This is a test of the directional identities in a five-dimensional
Heisenberg algebra. It makes both the curvature of the unmodified lifts
and the Higgs bracket nonzero, with cancellation in the total curvature.
It does not assert the existence of a global bundle with these data.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Heisenberg

open Complex

def L := Fin 5 → ℂ

instance : AddCommGroup L := inferInstanceAs (AddCommGroup (Fin 5 → ℂ))
instance : Module ℂ L := inferInstanceAs (Module ℂ (Fin 5 → ℂ))
instance : Module ℝ L := inferInstanceAs (Module ℝ (Fin 5 → ℂ))

def atCoord (x : L) (i : Fin 5) := x i

@[simp] theorem at_zero (i) : atCoord 0 i = 0 := rfl
@[simp] theorem at_add (x y : L) (i) : atCoord (x + y) i = atCoord x i + atCoord y i := rfl
@[simp] theorem at_sub (x y : L) (i) : atCoord (x - y) i = atCoord x i - atCoord y i := rfl
@[simp] theorem at_neg (x : L) (i) : atCoord (-x) i = -atCoord x i := rfl
@[simp] theorem at_smul (a : ℂ) (x : L) (i) : atCoord (a • x) i = a * atCoord x i := rfl
@[simp] theorem at_smul_real (a : ℝ) (x : L) (i) : atCoord (a • x) i = a • atCoord x i := rfl

def Z (z : ℂ) : L := ![0,0,0,0,z]
def br (x y : L) : L := Z (atCoord x 0 * atCoord y 1 - atCoord y 0 * atCoord x 1 +
  (atCoord x 2 * atCoord y 3 - atCoord y 2 * atCoord x 3))

@[simp] theorem z0 : Z 0 = 0 := by funext i; fin_cases i <;> rfl
theorem zadd (a b : ℂ) : Z (a + b) = Z a + Z b := by
  funext i
  change (Z (a + b)) i = Z a i + Z b i
  fin_cases i <;> simp [Z]
theorem zsmul (r a : ℂ) : Z (r*a) = r • Z a := by
  funext i
  change (Z (r*a)) i = r * Z a i
  fin_cases i <;> simp [Z]

@[simp] theorem brZ (x : L) (r : ℂ) : br x (Z r) = 0 := by
  simp [br, atCoord, Z]
  exact z0
@[simp] theorem Zbr (r : ℂ) (x : L) : br (Z r) x = 0 := by
  simp [br, atCoord, Z]
  exact z0

instance : LieRing L where
  bracket := br
  add_lie x y z := by
    change br (x + y) z = br x z + br y z
    simp only [br, at_add, ← zadd]
    congr 1
    ring
  lie_add x y z := by
    change br x (y + z) = br x y + br x z
    simp only [br, at_add, ← zadd]
    congr 1
    ring
  lie_self x := by
    change br x x = 0
    simp [br]
  leibniz_lie x y z := by
    change br x (br y z) = br (br x y) z + br y (br x z)
    have center (u v : L) : ∃ r, br u v = Z r := by unfold br; exact ⟨_,rfl⟩
    obtain ⟨_,h⟩ := center y z
    obtain ⟨_,i⟩ := center x y
    obtain ⟨_,j⟩ := center x z
    rw [h,brZ,i,Zbr,j,brZ,add_zero]

instance : LieAlgebra ℂ L where
  lie_smul r x y := by
    change br x (r • y) = r • br x y
    simp only [br, at_smul, ← zsmul]
    congr 1
    ring

def k : Submodule ℝ L where
  carrier := {x | (∀ i, (atCoord x i).im = 0) ∧ atCoord x 2 = 0 ∧ atCoord x 3 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,h2,h3⟩ ⟨hy,h2',h3'⟩
    simp [hx,hy,h2,h3,h2',h3']
  smul_mem' := by
    rintro a x ⟨hx,h2,h3⟩
    simp [hx,h2,h3]

theorem totallyReal : ∀ x ∈ k, I • x ∈ k → x = 0 := by
  rintro x ⟨hx,_,_⟩ ⟨hi,_,_⟩
  funext i
  apply Complex.ext
  · change (atCoord x i).re = 0
    simpa using hi i
  · exact hx i

def ev : L →ₗ[ℂ] ℂ where
  toFun x := atCoord x 0 + 2 * I * atCoord x 1
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

def μ : L →ₗ[ℝ] ℝ where
  toFun x := 2 * (atCoord x 4).re
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

theorem equivariant : ∀ x ∈ k, ∀ y ∈ k, μ ⁅x,y⁆ = (inner ℂ (ev x) (ev y)).im := by
  rintro x ⟨hx,h2,h3⟩ y ⟨hy,h2',h3'⟩
  change 2 * (atCoord (br x y) 4).re = _
  have z4 (r : ℂ) : atCoord (Z r) 4 = r := rfl
  simp [br, z4, ev, h2,h3,h2',h3', RCLike.inner_apply, hx, hy]
  ring

def A : L := ![0,0,1,I,0]
def B : L := ![0,0,1,-I,0]
def X : L := ![1,0,0,0,0]
def Y : L := ![0,1,0,0,0]

def d : Direction ℂ L where
  A := A
  B := B
  X := X
  Y := Y
  k := k
  totallyReal := totallyReal
  x_mem := by
    refine ⟨?_, rfl, rfl⟩
    intro i
    fin_cases i <;> rfl
  y_mem := by
    refine ⟨?_, rfl, rfl⟩
    intro i
    fin_cases i <;> rfl
  ev := ev
  μ := μ
  equivariant := equivariant

theorem preserves : d.Preserves := by
  intro v hv
  have h (x : L) (hx : atCoord x 0 = 0) (hy : atCoord x 1 = 0) : ⁅x,v⁆ = 0 := by
    change br x v = 0
    simp [br, hx, hy, hv.2.1, hv.2.2]
  constructor
  · rw [h _ (by rw [at_add]; simp [d,A,B,atCoord]) (by rw [at_add]; simp [d,A,B,atCoord])]
    exact d.k.zero_mem
  · rw [h _ (by rw [at_smul, at_sub]; simp [d,A,B,atCoord])
      (by rw [at_smul, at_sub]; simp [d,A,B,atCoord])]
    exact d.k.zero_mem

theorem flat : d.curvature = 0 := by
  change br (A + (X + I • Y)) (B + (-X + I • Y)) = 0
  simp only [br, at_add, at_neg, at_smul]
  simp [atCoord, A,B,X,Y]

theorem higgs : d.pseudoDouble = 0 := by
  change br (X + I • Y) B = 0
  simp only [br, at_add, at_smul]
  simp [atCoord, B,X,Y]

theorem theta_value : d.ev d.theta = -1 := by
  change ev (X + I • Y) = -1
  rw [map_add,map_smul]
  norm_num [ev,atCoord,X,Y]
  ring_nf
  norm_num

theorem bar_value : d.ev d.thetaBar = -3 := by
  change ev (-X + I • Y) = -3
  rw [map_add,map_neg,map_smul]
  norm_num [ev,atCoord,X,Y]
  ring_nf
  norm_num

theorem curvature_value : d.μ (diag ⁅d.A,d.B⁆) = -8 := by
  change 2 * (atCoord (diag (br A B)) 4).re = -8
  have z4 (r : ℂ) : atCoord (Z r) 4 = r := rfl
  simp only [diag,br,at_neg,at_smul,at_add,z4]
  norm_num [atCoord,A,B]

/-- The unmodified curvature contributes −8 and the opposing
Higgs bracket contributes +8. Both Higgs coefficients are nonzero. -/
theorem nonzero_harmonic_test :
    d.μ (diag ⁅d.A,d.B⁆) = -8 ∧ d.μ (diag ⁅d.theta,d.thetaBar⁆) = 8 ∧
    d.ev d.theta = -1 ∧ d.ev d.thetaBar = -3 ∧
    ‖(0:ℂ)‖^2 + ‖d.ev d.thetaBar‖^2 - (‖(0:ℂ)‖^2 + ‖d.ev d.theta‖^2) = 8 := by
  have iden := harmonic_identity 0 0 _ _ 8 8 0 d rfl rfl (by simp)
    (by rw [curvature_value]; norm_num) preserves flat higgs
  simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, sub_zero] at iden
  exact ⟨curvature_value, d.higgs_comoment.symm.trans iden, theta_value, bar_value,
    by simpa using iden⟩

end NonlinearBKNMorphism.Coupling.Heisenberg
