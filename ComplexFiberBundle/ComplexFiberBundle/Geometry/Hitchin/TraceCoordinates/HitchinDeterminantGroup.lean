import ComplexFiberBundle.Geometry.GaugeTheory.HitchinRepresentedTransporters

/-! # The determinant-one Lie group in matrix coordinates -/

noncomputable section

open Filter Set
open scoped ContDiff Topology BigOperators

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ

private def entryReal (i j : ι) : Mat →L[ℝ] ℂ :=
  (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap

/-- The determinant is smooth in the real matrix entries. -/
theorem contDiff_matrixDet : ContDiff ℝ ∞ (Matrix.det : Mat → ℂ) := by
  have formula : (Matrix.det : Mat → ℂ) = fun a =>
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, a (σ i) i :=
    funext Matrix.det_apply'
  rw [formula]
  apply ContDiff.sum
  intro σ _
  exact contDiff_const.mul (contDiff_prod fun i _ => (entryReal (σ i) i).contDiff)

private theorem hasDerivAt_det_add_smul_identity (a : Mat) :
    HasDerivAt (fun t : ℝ => ((1 : Mat) + t • a).det) a.trace 0 := by
  classical
  let signC (σ : Equiv.Perm ι) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  let value (σ : Equiv.Perm ι) (i : ι) (t : ℝ) : ℂ := ((1 : Mat) + t • a) (σ i) i
  let variation (σ : Equiv.Perm ι) : ℂ :=
    ∑ j : ι, (∏ i ∈ Finset.univ.erase j, (1 : Mat) (σ i) i) • a (σ j) j
  have piece (σ : Equiv.Perm ι) (j : ι) :
      HasDerivAt (value σ j) (a (σ j) j) 0 := by
    simpa only [value,Matrix.add_apply,Matrix.smul_apply,one_smul,id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (a (σ j) j)).const_add ((1 : Mat) (σ j) j)
  have product (σ : Equiv.Perm ι) : HasDerivAt (fun t => ∏ j, value σ j t) (variation σ) 0 := by
    simpa only [variation,value,zero_smul,add_zero] using
      (HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset ι)) fun j _ => piece σ j)
  have d : HasDerivAt (fun t => ∑ σ, signC σ * ∏ j, value σ j t)
      (∑ σ, signC σ * variation σ) 0 :=
    HasDerivAt.fun_sum fun σ _ => (product σ).const_mul (signC σ)
  have moved (σ : Equiv.Perm ι) (hσ : σ ≠ 1) (j : ι) : ∃ i, i ≠ j ∧ σ i ≠ i := by
    by_contra! all
    apply hσ
    ext i
    change σ i = i
    by_cases hi : i = j
    · subst i
      by_contra hj
      exact hj (σ.injective (all (σ j) hj))
    · exact all i hi
  have vanish (σ : Equiv.Perm ι) (hσ : σ ≠ 1) : variation σ = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    obtain ⟨i,ne,move⟩ := moved σ hσ j
    have zero : (∏ i ∈ Finset.univ.erase j, (1 : Mat) (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
        (Matrix.one_apply_ne move)
    rw [zero,zero_smul]
  have result : (∑ σ, signC σ * variation σ) = a.trace := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
    · have id (i : ι) : (1 : Equiv.Perm ι) i = i := rfl
      have entry (i : ι) : (1 : Mat) ((1 : Equiv.Perm ι) i) i = 1 := by
        change (1 : Mat) i i = 1
        exact Matrix.one_apply_eq i
      simp [signC,variation,id,entry,Matrix.trace,Matrix.diag]
    · intro σ _ hσ
      rw [vanish σ hσ,mul_zero]
    · simp
  rw [result] at d
  simpa only [signC,value,← Matrix.det_apply'] using d

/-- The real derivative of the complex determinant at the identity
is the complex trace. -/
theorem hasFDerivAt_matrixDet_one :
    HasFDerivAt (Matrix.det : Mat → ℂ) (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap 1 := by
  have sm : ContDiffAt ℝ ∞ (Matrix.det : Mat → ℂ) 1 := contDiff_matrixDet.contDiffAt
  have h := sm.differentiableAt (by simp)
  refine h.hasFDerivAt.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro a
  have line : HasDerivAt (fun t : ℝ => (1 : Mat) + t • a) a 0 := by
    simpa only [one_smul,id_eq] using! ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add (1 : Mat)
  have point : (1 : Mat) = 1 + (0 : ℝ) • a := by simp
  have along := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 line point
  exact along.unique (hasDerivAt_det_add_smul_identity a)

private def determinantAction (a : Mat) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ a.det

private theorem contDiff_determinantAction :
    ContDiff ℝ ∞ (determinantAction (ι := ι)) :=
  (ContinuousLinearMap.mul ℝ ℂ).contDiff.comp contDiff_matrixDet

/-- The one-dimensional determinant representation, viewed over the
real scalar field for the ambient Banach-algebra chart. -/
def determinantRepresentation : SmoothUnitRepresentation Mat ℂ where
  action := determinantAction
  action_one := by
    ext z
    simp [determinantAction]
  action_mul a b := by
    ext z
    change (↑(a * b) : Mat).det * z = (a : Mat).det * ((b : Mat).det * z)
    rw [Units.val_mul,Matrix.det_mul,mul_assoc]
  differentiable _ := contDiff_determinantAction.differentiable (by simp) _

/-- The Lie model of the determinant-one matrix group. -/
def tracelessMatrixLie : Submodule ℝ Mat := LinearMap.ker (Matrix.traceLinearMap ι ℝ ℂ)

theorem determinantRepresentation_stabilizer :
    (determinantRepresentation (ι := ι)).stabilizer 1 = determinantOneMatrixUnits ι := by
  ext a
  change (a : Mat).det * 1 = 1 ↔ Units.map Matrix.detMonoidHom a = 1
  rw [mul_one]
  exact ⟨fun h => Units.ext h,fun h => congrArg Units.val h⟩

theorem determinantRepresentation_stabilizerLie :
    (determinantRepresentation (ι := ι)).stabilizerLie 1 = tracelessMatrixLie := by
  have d := (ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp 1 (hasFDerivAt_matrixDet_one (ι := ι))
  have df := d.fderiv
  ext a
  rw [SmoothUnitRepresentation.mem_stabilizerLie]
  change fderiv ℝ (determinantAction (ι := ι)) 1 a 1 = 0 ↔ a.trace = 0
  change fderiv ℝ (determinantAction (ι := ι)) 1 = _ at df
  rw [df]
  change a.trace * 1 = 0 ↔ a.trace = 0
  rw [mul_one]

/-- The exponential chart of the actual determinant-one subgroup,
with Lie algebra given by the kernel of the trace. -/
def determinantOne_exponentialChart :
    MatrixGroupExponentialChart (determinantOneMatrixUnits ι) (tracelessMatrixLie (ι := ι)) := by
  rw [← determinantRepresentation_stabilizer,← determinantRepresentation_stabilizerLie]
  exact (determinantRepresentation (ι := ι)).stabilizerExponentialChart 1
    contDiff_determinantAction.contDiffAt

theorem matrixAdjoint_mem_traceless (a : (determinantOneMatrixUnits ι)) (v : tracelessMatrixLie (ι := ι)) :
    matrixAdjoint a.val v.val ∈ tracelessMatrixLie (ι := ι) := by
  change Matrix.trace (matrixAdjoint a.val v.val) = 0
  rw [matrixAdjoint_apply,Matrix.trace_units_conj]
  exact v.property

theorem exponentialUnit_mem_determinantOne (v : tracelessMatrixLie (ι := ι)) :
    exponentialUnit v.val ∈ determinantOneMatrixUnits ι := by
  have hv : v.val ∈ (determinantRepresentation (ι := ι)).stabilizerLie 1 := by
    rw [determinantRepresentation_stabilizerLie]
    exact v.property
  rw [← determinantRepresentation_stabilizer]
  exact (determinantRepresentation (ι := ι)).exponentialUnit_mem 1 ⟨v.val,hv⟩

section Pairing

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 170000

variable [Nonempty ι]

local notation "L" => tracelessMatrixLie (ι := ι)

private def tracePairingLinear : L →ₗ[ℝ] Module.Dual ℝ L :=
  LinearMap.mk₂ ℝ (fun (a b : L) => (Matrix.trace (a.val * b.val)).re)
    (fun a b c => by simp [add_mul,Matrix.trace_add,Complex.add_re])
    (fun r a b => by
      change (Matrix.trace ((r • a.val) * b.val)).re = r • _
      rw [smul_mul_assoc,Matrix.trace_smul]
      exact Complex.reCLM.map_smul r _)
    (fun a b c => by simp [mul_add,Matrix.trace_add,Complex.add_re])
    (fun r a b => by
      change (Matrix.trace (a.val * (r • b.val))).re = r • _
      rw [mul_smul_comm,Matrix.trace_smul]
      exact Complex.reCLM.map_smul r _)

private theorem tracePairingLinear_injective :
    Function.Injective (tracePairingLinear (ι := ι)) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro a ha
  have h : tracePairingLinear a = 0 := ha
  have htr : a.val.trace = 0 := a.property
  have entry (i j : ι) (c : ℂ) : (a.val i j * c).re = 0 := by
    let b := Matrix.single j i c
    let k := b.trace / (Fintype.card ι : ℂ)
    have nonzero : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have tm : (b - k • 1) ∈ L := by
      change Matrix.trace (b - k • 1) = 0
      rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,
        show k * (Fintype.card ι : ℂ) = b.trace from div_mul_cancel₀ _ nonzero,sub_self]
    let v : L := ⟨b - k • 1,tm⟩
    have hv : (Matrix.trace (a.val * (b - k • 1))).re = 0 :=
      DFunLike.congr_fun h v
    have trb : Matrix.trace (a.val * b) = a.val i j * c := by
      exact Matrix.trace_mul_single _ _ _ _
    rwa [mul_sub,mul_smul_comm,mul_one,Matrix.trace_sub,Matrix.trace_smul,htr,smul_zero,sub_zero,trb] at hv
  apply (Submodule.mem_bot ℝ).2
  apply Subtype.ext
  ext i j
  have re := entry i j 1
  have im := entry i j Complex.I
  rw [mul_one] at re
  rw [Complex.mul_I_re,neg_eq_zero] at im
  exact Complex.ext re im

/-- The real part of the trace pairing identifies the traceless
matrix Lie algebra with its real dual. -/
def tracelessTracePairing : L ≃ₗ[ℝ] Module.Dual ℝ L :=
  LinearMap.linearEquivOfInjective tracePairingLinear tracePairingLinear_injective
    (Subspace.dual_finrank_eq (K := ℝ) (V := L)).symm

theorem tracelessTracePairing_preserves
    (a : determinantOneMatrixUnits ι) (x y : L) :
    tracelessTracePairing
        (matrixAdjointOn (determinantOneMatrixUnits ι) L matrixAdjoint_mem_traceless a x)
        (matrixAdjointOn (determinantOneMatrixUnits ι) L matrixAdjoint_mem_traceless a y) =
      tracelessTracePairing x y := by
  change (Matrix.trace (matrixAdjoint a.val x.val * matrixAdjoint a.val y.val)).re =
    (Matrix.trace (x.val * y.val)).re
  rw [matrixAdjoint_apply,matrixAdjoint_apply]
  let g := a.val
  change (Matrix.trace ((g : Mat) * x.val * (↑g⁻¹ : Mat) *
    ((g : Mat) * y.val * (↑g⁻¹ : Mat)))).re = _
  have cancel : (↑g⁻¹ : Mat) * (g : Mat) = 1 := congrArg Units.val (inv_mul_cancel g)
  have eq : (g : Mat) * x.val * (↑g⁻¹ : Mat) * ((g : Mat) * y.val * (↑g⁻¹ : Mat)) =
      (g : Mat) * (x.val * y.val) * (↑g⁻¹ : Mat) := by
    simp only [mul_assoc]
    rw [← mul_assoc (↑g⁻¹ : Mat) (g : Mat),cancel,one_mul]
  rw [eq,Matrix.trace_units_conj]

end Pairing

end NonlinearHodge.PaperGeometry.RelativeHolonomy
