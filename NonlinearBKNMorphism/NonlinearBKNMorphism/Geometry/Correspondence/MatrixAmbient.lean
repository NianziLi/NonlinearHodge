import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.MvPolynomial
import NonlinearBKNMorphism.Geometry.FlatBundles.AdmissibleFlatMorphism

/-!
# The affine matrix model of a reductive group

In the two blocks recording a matrix and its inverse, multiplication acts
in opposite orders. It extends to an associative complex bilinear map on
the entire coordinate space. The two inverse identities first cut out
the ambient general linear group. The remaining polynomial equations
then cut out the given closed subgroup.
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

section Coordinates

variable {n : ℕ}

private def block (b : Bool) :
    (Slot n → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun x := Matrix.of fun i j => x (b, i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem block_ext {x y : Slot n → ℂ}
    (ht : block true x = block true y) (hf : block false x = block false y) : x = y := by
  funext ⟨b, i, j⟩
  cases b
  · exact congrArg (fun M => M i j) hf
  · exact congrArg (fun M => M i j) ht

private theorem block_forward (g : LinearUnits n) :
    block true (entries g) = LinearMap.toMatrixAlgEquiv' g.val := by
  apply Matrix.ext
  intro i j
  change entries g (true, i, j) = _
  simp [entries]
  exact congrArg (fun v => g.val v i) (funext fun k => (Pi.single_apply _ _ k).symm)

private theorem block_backward (g : LinearUnits n) :
    block false (entries g) = LinearMap.toMatrixAlgEquiv' (g⁻¹).val :=
  block_forward g⁻¹

private def product (x y : Slot n → ℂ) (s : Slot n) : ℂ :=
  if s.1 then (block true x * block true y) s.2.1 s.2.2
  else (block false y * block false x) s.2.1 s.2.2

private theorem product_forward (x y : Slot n → ℂ) :
    block true (product x y) = block true x * block true y := rfl

private theorem product_backward (x y : Slot n → ℂ) :
    block false (product x y) = block false y * block false x := rfl

private def bilinear :
    (Slot n → ℂ) →ₗ[ℂ] (Slot n → ℂ) →ₗ[ℂ] (Slot n → ℂ) :=
  LinearMap.mk₂ ℂ product
    (by
      intros
      apply block_ext <;> simp only [map_add, product_forward, product_backward, add_mul, mul_add])
    (by
      intros
      apply block_ext <;> simp only [map_smul, product_forward, product_backward, smul_mul_assoc,
        mul_smul_comm])
    (by
      intros
      apply block_ext <;> simp only [map_add, product_forward, product_backward, add_mul, mul_add])
    (by
      intros
      apply block_ext <;> simp only [map_smul, product_forward, product_backward, smul_mul_assoc,
        mul_smul_comm])

end Coordinates

variable (G : ReductiveGroup)

/-- The product of the matrix algebra and the opposite matrix algebra. -/
def ambientMul :
    (Slot G.n → ℂ) →L[ℂ] (Slot G.n → ℂ) →L[ℂ] (Slot G.n → ℂ) :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp bilinear)

theorem ambientMul_coord (x y : G.Points) :
    G.ambientMul (G.coord x) (G.coord y) = G.coord (x * y) := by
  change product (entries x.val) (entries y.val) = entries (x.val * y.val)
  apply block_ext
  · rw [product_forward, block_forward, block_forward, block_forward, Units.val_mul, map_mul]
  · rw [product_backward, block_backward, block_backward, block_backward, mul_inv_rev,
      Units.val_mul, map_mul]

theorem ambientMul_one (v : Slot G.n → ℂ) : G.ambientMul v (G.coord 1) = v := by
  change product v (entries (1 : LinearUnits G.n)) = v
  apply block_ext
  · simp [product_forward, block_forward]
  · simp [product_backward, block_backward]

theorem one_ambientMul (v : Slot G.n → ℂ) : G.ambientMul (G.coord 1) v = v := by
  change product (entries (1 : LinearUnits G.n)) v = v
  apply block_ext
  · simp [product_forward, block_forward]
  · simp [product_backward, block_backward]

theorem ambientMul_assoc (u v w : Slot G.n → ℂ) :
    G.ambientMul (G.ambientMul u v) w = G.ambientMul u (G.ambientMul v w) := by
  change product (product u v) w = product u (product v w)
  apply block_ext
  · simp only [product_forward, mul_assoc]
  · simp only [product_backward, mul_assoc]

theorem coord_injective : Function.Injective G.coord := by
  intro x y h
  apply Subtype.ext
  apply Units.ext
  apply LinearMap.toMatrixAlgEquiv'.injective
  rw [← block_forward, ← block_forward]
  exact congrArg (block true) h

section Equations

variable {n : ℕ}

open MvPolynomial

/-- Taking both choices of `b` gives both orders of the inverse identity. -/
private def inverseEq (b : Bool) (i j : Fin n) : MvPolynomial (Slot n) ℂ :=
  (∑ k : Fin n, X (b, i, k) * X (!b, k, j)) - C ((1 : Matrix (Fin n) (Fin n) ℂ) i j)

private theorem eval_inverseEq (z : Slot n → ℂ) (b : Bool) (i j : Fin n) :
    eval z (inverseEq b i j) = (block b z * block (!b) z) i j -
      (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  simp only [inverseEq, map_sub, map_sum, map_mul, eval_X, eval_C, Matrix.mul_apply]
  rfl

private theorem inverseEq_entries (g : LinearUnits n) (b : Bool) (i j : Fin n) :
    eval (entries g) (inverseEq b i j) = 0 := by
  rw [eval_inverseEq]
  have h : block b (entries g) * block (!b) (entries g) = 1 := by
    cases b <;> simp only [Bool.not_true, Bool.not_false, block_forward, block_backward,
      ← map_mul, Units.inv_mul, Units.mul_inv, map_one]
  rw [h, sub_self]

private theorem exists_entries (z : Slot n → ℂ)
    (h : ∀ b : Bool, block b z * block (!b) z = 1) : ∃ g : LinearUnits n, entries g = z := by
  let g : LinearUnits n :=
    { val := Matrix.toLinAlgEquiv' (block true z)
      inv := Matrix.toLinAlgEquiv' (block false z)
      val_inv := by rw [← map_mul, show block true z * block false z = 1 from h true, map_one]
      inv_val := by rw [← map_mul, show block false z * block true z = 1 from h false, map_one] }
  refine ⟨g, block_ext ?_ ?_⟩
  · rw [block_forward]
    exact LinearMap.toMatrixAlgEquiv'.apply_symm_apply _
  · rw [block_backward]
    exact LinearMap.toMatrixAlgEquiv'.apply_symm_apply _

/-- The equations valid in the subgroup cut out its image in the entire
affine coordinate space, including the equations for invertibility. -/
theorem mem_range_coord_iff (z : Slot G.n → ℂ) :
    z ∈ Set.range G.coord ↔
      ∀ P : MvPolynomial (Slot G.n) ℂ, (∀ g : G.Points, eval (G.coord g) P = 0) →
        eval z P = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ P hp
    exact hp g
  intro hz
  obtain ⟨g, rfl⟩ := exists_entries z (by
    intro b
    apply Matrix.ext
    intro i j
    have he := hz (inverseEq b i j) (fun x => inverseEq_entries x.val b i j)
    rw [eval_inverseEq, sub_eq_zero] at he
    exact he)
  have hg : g ∈ (G.subgroup : Set (LinearUnits G.n)) := by
    rw [← G.closed]
    intro P hp
    exact hz P (fun x => hp x.val x.property)
  exact ⟨⟨g, hg⟩, rfl⟩

theorem isClosed_range_coord : IsClosed (Set.range G.coord) := by
  let S := {P : MvPolynomial (Slot G.n) ℂ // ∀ g : G.Points, eval (G.coord g) P = 0}
  have he : Set.range G.coord = ⋂ P : S, {z | eval z P.val = 0} := by
    ext z
    rw [G.mem_range_coord_iff, Set.mem_iInter]
    exact ⟨fun h p => h p.val p.property, fun h p hp => h ⟨p, hp⟩⟩
  rw [he]
  exact isClosed_iInter fun p => isClosed_eq (continuous_eval p.val) continuous_const

end Equations

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
