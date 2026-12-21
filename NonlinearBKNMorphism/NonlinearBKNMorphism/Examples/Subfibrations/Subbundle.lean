module
public import NonlinearBKNMorphism.Geometry.Subbundles.Invariant
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Tactic.FieldSimp

/-!
# Example 4.22

The argument that the first summand is invariant under the Higgs field
but not under the flat connection works at every point where φ ≠ 0.
We also check both harmonic bundle equations on a nonconstant local
solution on the disk, with metric-adapted coefficients.
-/
@[expose] public noncomputable section
namespace NonlinearBKNMorphism.Subbundles

open Matrix Complex Filter
open scoped Matrix ComplexConjugate Topology

/-- The triangular Higgs field in a split unitary frame. -/
def upper (φ : ℂ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
  Matrix.fromBlocks 0 (fun _ _ => φ) 0 0

theorem higgs_not_flat_subfib (c : Slice Unit Unit) (φ : ℂ) (hne : φ ≠ 0)
    (hθ : c.θ 0 = upper φ) (hA : (c.A 0).toBlocks₁₂ = 0) :
    c.Higgs ∧ ¬ c.Flat := by
  rw [c.higgs_iff, c.flat_iff, hA, hθ]
  refine ⟨⟨rfl, rfl⟩, fun h => hne ?_⟩
  exact congrFun (congrFun h.2 ()) ()

namespace Disk

private def db (f : ℂ → ℂ) : ℂ :=
  (fderiv ℝ f 0 1 + I * fderiv ℝ f 0 I) / 2

private theorem db_mul {f g : ℂ → ℂ} (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) :
    db (fun z => f z * g z) = db f * g 0 + f 0 * db g := by
  simp only [db, fderiv_fun_mul hf hg, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  ring

private theorem db_inv {f : ℂ → ℂ} (hf : DifferentiableAt ℝ f 0) (h : f 0 ≠ 0) :
    db (fun z => (f z)⁻¹) = -db f * (f 0)⁻¹ ^ 2 := by
  have e : (fun z => f z * (f z)⁻¹) =ᶠ[𝓝 0] fun _ => 1 :=
    (hf.continuousAt.eventually_ne h).mono fun _ hx => mul_inv_cancel₀ hx
  have eq : db (fun z => f z * (f z)⁻¹) = 0 := by
    simp [db, e.fderiv_eq (𝕜 := ℝ)]
  rw [db_mul (g := fun z => (f z)⁻¹) hf (hf.inv h)] at eq
  apply mul_left_cancel₀ h
  rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans eq)]
  field_simp

private theorem db_conj_shift (w : ℂ) : db (fun z => conj (w + z)) = 1 := by
  have h : fderiv ℝ (conj : ℂ → ℂ) 0 = conjCLE.toContinuousLinearMap := conjCLE.fderiv
  simp only [db, map_add, fderiv_const_add, h, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_one, conj_I, mul_neg, I_mul_I, neg_neg]
  norm_num

private theorem db_shift (w : ℂ) : db (fun z => w + z) = 0 := by
  have h : fderiv ℝ (fun z : ℂ => w + z) 0 = ContinuousLinearMap.id ℝ ℂ :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).const_add w).fderiv
  simp [db, h, I_mul_I]

private theorem conj_diff (w : ℂ) : DifferentiableAt ℝ (fun z => conj (w + z)) 0 :=
  conjCLE.differentiableAt.comp (0 : ℂ) ((differentiableAt_const _).add differentiableAt_id)

def b (w z : ℂ) := (1 - (w + z) * conj (w + z))⁻¹
def a (w z : ℂ) := (2 : ℂ)⁻¹ * conj (w + z) * b w z

variable {w : ℂ}

private theorem reg_b (h : 1 - w * conj w ≠ 0) : DifferentiableAt ℝ (b w) 0 := by
  refine ((differentiableAt_const _).sub
    (((differentiableAt_const _).add differentiableAt_id).mul (conj_diff w))).inv ?_
  simpa using h

private theorem db_b (h : 1 - w * conj w ≠ 0) : db (b w) = w * b w 0 ^ 2 := by
  have h1 : DifferentiableAt ℝ (fun z : ℂ => w + z) 0 :=
    (differentiableAt_const _).add differentiableAt_id
  have h2 : DifferentiableAt ℝ (fun z => 1 - (w + z) * conj (w + z)) 0 := (differentiableAt_const (1 : ℂ)).sub (h1.mul (conj_diff w))
  have hf : ∀ f : ℂ → ℂ, db (fun z => 1 - f z) = -db f := by
    intro f
    simp only [db, fderiv_const_sub, _root_.neg_apply]
    ring
  unfold b
  rw [db_inv h2 (by simpa using h), hf, db_mul h1 (conj_diff w), db_shift, db_conj_shift]
  simp

private theorem db_a (h : 1 - w * conj w ≠ 0) : db (a w) = b w 0 ^ 2 / 2 := by
  have h1 : DifferentiableAt ℝ (fun z => (2 : ℂ)⁻¹ * conj (w + z)) 0 := (differentiableAt_const ((2 : ℂ)⁻¹)).mul (conj_diff w)
  have h2 : db (fun _ => (2 : ℂ)⁻¹) = 0 := by simp [db]
  unfold a
  rw [db_mul h1 (reg_b h), db_mul (differentiableAt_const _) (conj_diff w), h2,
    db_conj_shift, db_b h]
  simp only [b, add_zero]
  field_simp
  ring

private theorem db_neg (f : ℂ → ℂ) : db (fun z => -f z) = -db f := by
  simp only [db, fderiv_fun_neg, _root_.neg_apply]
  ring

private theorem db_zero : db (fun _ => 0) = 0 := by simp [db]

private theorem conj_two : conj (2 : ℂ) = 2 := by rw [← one_add_one_eq_two, map_add, map_one]

private theorem dz_adj {J : Type*} (M : ℂ → Matrix J J ℂ)
    (hd : ∀ i j, DifferentiableAt ℝ (fun z => M z i j) 0) :
    dz (fun z => (M z)ᴴ) = (dbar M)ᴴ := by
  ext i j
  have eq := fderiv_comp 0 (conjCLE.differentiableAt (x := M 0 j i)) (hd j i)
  change (fderiv ℝ (conjCLE ∘ (fun z => M z j i)) 0 1 -
    I * fderiv ℝ (conjCLE ∘ (fun z => M z j i)) 0 I) / 2 =
      conj (db (fun z => M z j i))
  rw [eq, conjCLE.fderiv]
  simp [db, conj_two, conj_I, sub_eq_add_neg]

abbrev End₂ := Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ

def diag2 (z : ℂ) : End₂ :=
  Matrix.fromBlocks (fun _ _ => z) 0 0 (fun _ _ => -z)

def data (w : ℂ) : Slice Unit Unit :=
  ⟨fun z => diag2 (a w z), fun z => upper (b w z)⟩

private theorem dbar_A (h : 1 - w * conj w ≠ 0) :
    dbar (data w).A = diag2 (b w 0 ^ 2 / 2) := by
  ext (i|i) (j|j)
  · exact db_a h
  · exact db_zero
  · exact db_zero
  · exact (db_neg (a w)).trans (congrArg Neg.neg (db_a h))

private theorem dbar_θ (h : 1 - w * conj w ≠ 0) :
    dbar (data w).θ = upper (w * b w 0 ^ 2) := by
  ext (i|i) (j|j)
  · exact db_zero
  · exact db_b h
  · exact db_zero
  · exact db_zero

private theorem reg_A (h : 1 - w * conj w ≠ 0) :
    ∀ i j, DifferentiableAt ℝ (fun z => (data w).A z i j) 0 := by
  have hx : DifferentiableAt ℝ (a w) 0 :=
    ((differentiableAt_const _).mul (conj_diff w)).mul (reg_b h)
  rintro (i|i) (j|j)
  · exact hx
  · exact differentiableAt_const 0
  · exact differentiableAt_const 0
  · exact hx.neg

private theorem b_real (w : ℂ) : conj (b w 0) = b w 0 := by
  simp [b, mul_comm]

theorem hitchin (h : 1 - w * conj w ≠ 0) : (data w).Hitchin := by
  unfold Slice.Hitchin curvature
  rw [dz_adj _ (reg_A h), dbar_A h]
  ext (i|i) (j|j) <;>
    simp [data, diag2, upper, Matrix.fromBlocks, Matrix.mul_apply,
      Fintype.sum_sum_type, b_real] <;> ring

theorem holomorphic (h : 1 - w * conj w ≠ 0) : (data w).HolomorphicField := by
  unfold Slice.HolomorphicField
  rw [dbar_θ h]
  ext (i|i) (j|j) <;>
    simp [data, diag2, upper, Matrix.fromBlocks, conj_two, Matrix.mul_apply,
      Fintype.sum_sum_type, a, b_real]
  ring

/-- An actual nonconstant solution in a split unitary frame on the disk.
It tests the local obstruction. Global existence on a compact curve
uses the harmonic metric theorem invoked in Example 4.22. -/
theorem disk_example (hw : ‖w‖ < 1) :
    (data w).Hitchin ∧ (data w).HolomorphicField ∧
    (data w).Higgs ∧ ¬(data w).Flat := by
  have h : 1 - w * conj w ≠ 0 := by
    intro e
    have hz := congrArg norm (sub_eq_zero.mp e)
    rw [norm_one, norm_mul, norm_conj] at hz
    nlinarith [norm_nonneg w]
  refine ⟨hitchin h, holomorphic h, higgs_not_flat_subfib _ (b w 0) ?_ rfl rfl⟩
  simpa [b] using h

/-- The induced line has strictly negative Chern curvature in this
model. This also checks the sign of the Gauss formula. -/
theorem degree_negative (hw : ‖w‖ < 1) : (data w).degreeDensity < 0 := by
  obtain ⟨h, _, hg, nf⟩ := disk_example hw
  have ne : (data w).firstDefect ≠ 0 := mt ((data w).first_zero_iff hg).mp nf
  rw [(data w).degree_eq h, (data w).second_zero_iff.mpr hg, zero_sub]
  exact neg_neg_of_pos (lt_of_le_of_ne (data w).first_nonneg ne.symm)

end Disk
end NonlinearBKNMorphism.Subbundles
