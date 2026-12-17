import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinTraceMonodromy
import Mathlib.Data.Matrix.Basis

/-! # Trace words separate irreducible matrix orbits -/

noncomputable section

open Set

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

local notation "Mat" => Matrix ι ι ℂ
local notation "V" => (ι → ℂ)

/-- Every complex algebra automorphism of a full matrix algebra is
implemented by an invertible change of basis. -/
theorem matrixAlgEquiv_is_conjugation (f : Mat ≃ₐ[ℂ] Mat) :
    ∃ P : Matˣ, ∀ a : Mat, f a = (P : Mat) * a * (↑P⁻¹ : Mat) := by
  let p : ι := Classical.choice ‹Nonempty ι›
  let e : V := Pi.single p 1
  let col : V →ₗ[ℂ] Mat :=
    { toFun := fun v => Matrix.of fun i j => if j = p then v i else 0
      map_add' := by intro v w; ext i j; by_cases hj : j = p <;> simp [hj]
      map_smul' := by intro c v; ext i j; by_cases hj : j = p <;> simp [hj] }
  have colMul (a : Mat) (v : V) : col (a.mulVec v) = a * col v := by
    ext i j
    by_cases hj : j = p <;> simp [col,hj,Matrix.mul_apply,Matrix.mulVec,dotProduct]
  have fcol : f (col e) ≠ 0 := by
    intro h
    have z : col e = 0 := f.injective (h.trans f.map_zero.symm)
    have hh := congrArg (fun m : Mat => m p p) z
    simp [col,e] at hh
  obtain ⟨w,hw⟩ : ∃ w : V, (f (col e)).mulVec w ≠ 0 := by
    by_contra! all
    apply fcol
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    simpa only [Matrix.toLin'_apply',Matrix.mulVecLin_apply,map_zero,LinearMap.zero_apply] using all v
  let T : V →ₗ[ℂ] V :=
    { toFun := fun v => (f (col v)).mulVec w
      map_add' := by intro x y; rw [map_add,map_add,Matrix.add_mulVec]
      map_smul' := by intro c v; rw [map_smul,map_smul,Matrix.smul_mulVec]; rfl }
  have intertwine (a : Mat) (v : V) : T (a.mulVec v) = (f a).mulVec (T v) := by
    change (f (col (a.mulVec v))).mulVec w = (f a).mulVec ((f (col v)).mulVec w)
    rw [colMul,map_mul,Matrix.mulVec_mulVec]
  have injective : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro v hv
    change T v = 0 at hv
    change v = 0
    by_contra h
    have nz : ∃ j, v j ≠ 0 := by
      by_contra! all
      exact h (funext all)
    obtain ⟨j,hj⟩ := nz
    let a : Mat := Matrix.single p j (v j)⁻¹
    have av : a.mulVec v = e := by
      rw [Matrix.single_mulVec,inv_mul_cancel₀ hj]
      funext i
      by_cases hi : i = p <;> simp [e,Function.update_apply,Pi.single_apply,hi]
    have eq := intertwine a v
    rw [av,hv,Matrix.mulVec_zero] at eq
    exact hw eq
  let mat : Mat := Matrix.toLin'.symm T
  have app (v : V) : mat.mulVec v = T v :=
    congrArg (fun L : V →ₗ[ℂ] V => L v) (LinearEquiv.apply_symm_apply Matrix.toLin' T)
  obtain ⟨P,hP⟩ : IsUnit mat := Matrix.mulVec_injective_iff_isUnit.mp (fun x y h => injective (by
    simpa only [← app] using h))
  refine ⟨P,fun a => ?_⟩
  have eq : f a * (P : Mat) = (P : Mat) * a := by
    rw [hP]
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    simp only [Matrix.toLin'_apply',Matrix.mulVecLin_apply,← Matrix.mulVec_mulVec,app,intertwine]
  have res := congrArg (fun x : Mat => x * (↑P⁻¹ : Mat)) eq
  change (f a * (P : Mat)) * (↑P⁻¹ : Mat) = (P : Mat) * a * (↑P⁻¹ : Mat) at res
  rwa [mul_assoc (f a),← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one] at res

/-- Two irreducible complex matrix tuples have identical traces of
all words precisely when they are simultaneously conjugate. -/
theorem traceWords_eq_iff_conjugate_of_irreducible (u v : J → Mat)
    (irreducibleU : ∀ S : Submodule ℂ V,
      (∀ j x, x ∈ S → (u j).mulVec x ∈ S) → S = ⊥ ∨ S = ⊤)
    (irreducibleV : ∀ S : Submodule ℂ V,
      (∀ j x, x ∈ S → (v j).mulVec x ∈ S) → S = ⊥ ∨ S = ⊤) :
    (∀ w, Matrix.trace (matrixWordValue u w) = Matrix.trace (matrixWordValue v w)) ↔
      ∃ a : Matˣ, ∀ j, v j = (a : Mat) * u j * (↑a⁻¹ : Mat) := by
  constructor
  · intro traces
    obtain ⟨f,hf⟩ := exists_matrixAlgEquiv_of_traceWords_eq u v
      (matrixWordValue_span_eq_top_of_irreducible u irreducibleU)
      (matrixWordValue_span_eq_top_of_irreducible v irreducibleV) traces
    obtain ⟨a,ha⟩ := matrixAlgEquiv_is_conjugation f
    exact ⟨a,fun j => (hf j).symm.trans (ha (u j))⟩
  · rintro ⟨a,ha⟩ w
    rw [funext ha,matrixWordValue_conj,Matrix.trace_units_conj]

section DeterminantOne

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Traces of words separate the actual orbit classes of irreducible
determinant-one surface representations. -/
theorem representedSurface_traceWords_eq_iff_orbit_eq_of_irreducible {g : ℕ}
    (x y : RepresentedSurface g (determinantOneMatrixUnits ι))
    (irreducibleX : ∀ S : Submodule ℂ V,
      (∀ j v, v ∈ S → ((x.val j).val : Mat).mulVec v ∈ S) → S = ⊥ ∨ S = ⊤)
    (irreducibleY : ∀ S : Submodule ℂ V,
      (∀ j v, v ∈ S → ((y.val j).val : Mat).mulVec v ∈ S) → S = ⊥ ∨ S = ⊤) :
    (∀ w, representedSurface_traceWord (determinantOneMatrixUnits ι) w (HitchinSlice.orbitMk x) =
      representedSurface_traceWord (determinantOneMatrixUnits ι) w (HitchinSlice.orbitMk y)) ↔
        HitchinSlice.orbitMk (G := determinantOneMatrixUnits ι) x = HitchinSlice.orbitMk y := by
  constructor
  · intro traces
    obtain ⟨a,ha⟩ := (traceWords_eq_iff_conjugate_of_irreducible
      (fun j => (x.val j).val.val) (fun j => (y.val j).val.val) irreducibleX irreducibleY).mp
        (fun w => traces w)
    have nonzero : (a : Mat).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (a : Mat)).mp a.isUnit)
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq ((a : Mat).det)⁻¹
      (Fintype.card_pos (α := ι))
    have det : (c • (a : Mat)).det = 1 := by
      rw [Matrix.det_smul,hc,inv_mul_cancel₀ nonzero]
    have isUnitMat : IsUnit (c • (a : Mat)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (det.symm ▸ isUnit_one)
    let b : determinantOneMatrixUnits ι := ⟨isUnitMat.unit,by
      apply Units.ext
      change (isUnitMat.unit : Mat).det = 1
      rw [isUnitMat.unit_spec,det]⟩
    have hval : (b.val : Mat) = c • (a : Mat) := isUnitMat.unit_spec
    have transport : b • x = y := by
      apply Subtype.ext
      funext j
      apply Subtype.ext
      have balance : b.val * (x.val j).val = (y.val j).val * b.val := by
        apply Units.ext
        change (b.val : Mat) * (x.val j).val.val = (y.val j).val.val * (b.val : Mat)
        rw [hval,smul_mul_assoc,mul_smul_comm]
        congr 1
        rw [ha j,mul_assoc ((a : Mat) * (x.val j).val.val),
          show (↑a⁻¹ : Mat) * (a : Mat) = 1 from congrArg Units.val (inv_mul_cancel a),mul_one]
      change b.val * (x.val j).val * b.val⁻¹ = (y.val j).val
      rw [balance,mul_inv_cancel_right]
    exact (HitchinSlice.orbitMk_eq_of_smul transport).symm
  · intro eq w
    exact congrArg (representedSurface_traceWord (determinantOneMatrixUnits ι) w) eq

end DeterminantOne

end NonlinearHodge.PaperGeometry.RelativeHolonomy
