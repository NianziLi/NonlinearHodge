import NonlinearBKNMorphism.Examples.Subfibrations.ProjectiveComoment

/-!
# Compatibility of Fubini–Study forms on all projective charts

The homogeneous line element is the squared norm of a wedge of a lift
and its derivative, divided by the fourth power of the norm of the lift.
Differentiating coordinate normalization gives exactly the two terms
needed for projective invariance. Polarization recovers the two-form.
-/

noncomputable section
open scoped LinearAlgebra.Projectivization Manifold Topology ComplexConjugate
open Set Filter Topology Projectivization MeasureTheory Complex

namespace NonlinearBKNMorphism.Subexamples.Conic.Projective

def wedgeNorm (w v : Rep) : ℝ :=
  ∑ i, ∑ j, ‖w i * v j - w j * v i‖^2

def homogeneousMetric (w v : Rep) : ℝ :=
  wedgeNorm w v / (2 * (∑ i, ‖w i‖^2)^2)

theorem homogeneous_invariant (w v : Rep) (a b : ℂ) (ha : a ≠ 0) :
    homogeneousMetric (a • w) (a • v + b • w) = homogeneousMetric w v := by
  have h (i j : Fin 3) :
      (a • w) i * (a • v + b • w) j - (a • w) j * (a • v + b • w) i =
        a^2 * (w i * v j - w j * v i) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  unfold homogeneousMetric wedgeNorm
  simp_rw [h,norm_mul,norm_pow, mul_pow, ← Finset.mul_sum]
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum]
  field_simp

def liftD (i : Order) (v : Patch) : Rep := fun k ↦ ![(0 : ℂ), v.1, v.2] (i.symm k)

@[simp] theorem liftD₀ (i : Order) (v : Patch) : liftD i v (i 0) = 0 := by simp [liftD]
@[simp] theorem liftD₁ (i : Order) (v : Patch) : liftD i v (i 1) = v.1 := by simp [liftD]
@[simp] theorem liftD₂ (i : Order) (v : Patch) : liftD i v (i 2) = v.2 := by simp [liftD]

theorem metric_lift (i : Order) (z v : Patch) :
    homogeneousMetric (lift i z) (liftD i v) = omega z v (I • v) := by
  have ha (k : Fin 3) :
      (∑ j, ‖lift i z k * liftD i v j - lift i z j * liftD i v k‖^2) =
      ∑ j, ‖lift i z k * liftD i v (i j) - lift i z (i j) * liftD i v k‖^2 :=
    (Equiv.sum_comp i _).symm
  rw [omega_metric]
  change _ = (g z * (‖v.1‖^2 + ‖v.2‖^2) - ‖cov z v‖^2) / (g z)^2
  rw [fs_plucker,homogeneousMetric,wedgeNorm,← Equiv.sum_comp i,
    ← Equiv.sum_comp i (fun k ↦ ‖lift i z k‖^2)]
  simp_rw [ha]
  simp [Fin.sum_univ_three,g,norm_sub_rev (z.2*v.1) (z.1*v.2)]
  field_simp
  ring

def changeCoord (i j : Order) := coord j ∘ point i

theorem normalized (i j : Order) (z : Patch) (hz : point i z ∈ patch j) :
    lift j (changeCoord i j z) = (lift i z (j 0))⁻¹ • lift i z := by
  have hn : lift i z (j 0) ≠ 0 := (mk_mem j _ _).mp hz
  rw [changeCoord, Function.comp_apply, point, coord_mk]
  funext k
  obtain ⟨k,rfl⟩ := j.surjective k
  fin_cases k <;> simp [ratio,hn,div_eq_mul_inv] <;> ring

theorem liftD_direction (i : Order) (z v : Patch) (k : Fin 3) :
    HasDerivAt (fun t : ℂ ↦ lift i (z + t • v) k) (liftD i v k) 0 := by
  obtain ⟨k,rfl⟩ := i.surjective k
  fin_cases k
  · change HasDerivAt (fun t : ℂ ↦ lift i (z + t • v) (i 0)) (liftD i v (i 0)) 0
    simp only [lift₀,liftD₀]
    exact hasDerivAt_const _ _
  · change HasDerivAt (fun t : ℂ ↦ lift i (z + t • v) (i 1)) (liftD i v (i 1)) 0
    simp only [lift₁,liftD₁,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℂ)).mul_const v.1).const_add z.1
  · change HasDerivAt (fun t : ℂ ↦ lift i (z + t • v) (i 2)) (liftD i v (i 2)) 0
    simp only [lift₂,liftD₂,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℂ)).mul_const v.2).const_add z.2

theorem overlap_differentiable (i j : Order) (z : Patch) (hz : point i z ∈ patch j) :
    DifferentiableAt ℂ (changeCoord i j) z := by
  have hn : lift i z (j 0) ≠ 0 := (mk_mem j _ _).mp hz
  have h (k : Fin 3) := (lift_smooth i k).contDiffAt (x := z)
  have he : changeCoord i j = fun x ↦ ratio j (lift i x) := funext fun x ↦ coord_mk _ _ _
  rw [he]
  have hn' : (fun w ↦ lift i w (j 0)) z ≠ 0 := hn
  exact (((h (j 1)).div (h (j 0)) hn').prodMk ((h (j 2)).div (h (j 0)) hn')).differentiableAt
    (by simp)

theorem liftD_normalized (i j : Order) (z v : Patch) (hz : point i z ∈ patch j) :
    liftD j (fderiv ℂ (changeCoord i j) z v) =
      (lift i z (j 0))⁻¹ • liftD i v +
        (-liftD i v (j 0) / lift i z (j 0)^2) • lift i z := by
  have hn : lift i z (j 0) ≠ 0 := (mk_mem j _ _).mp hz
  let q (t : ℂ) := z + t • v
  have hq : HasDerivAt q v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add z
  have hq₀ : q 0 = z := by simp [q]
  have hD : HasFDerivAt (changeCoord i j) (fderiv ℂ (changeCoord i j) z) (q 0) :=
    hq₀.symm ▸ (overlap_differentiable i j z hz).hasFDerivAt
  have hf := hD.comp_hasDerivAt _ hq
  have h (k : Fin 3) := (liftD_direction i z v k).div (liftD_direction i z v (j 0))
    (by simpa using hn)
  have he : changeCoord i j = fun x ↦ ratio j (lift i x) := funext fun x ↦ coord_mk _ _ _
  have hd := hf.unique (by rw [show changeCoord i j ∘ q = (fun x ↦ ratio j (lift i x)) ∘ q
      from congrArg (fun f ↦ f ∘ q) he]; exact (h (j 1)).prodMk (h (j 2)))
  rw [hd]
  funext k
  obtain ⟨k,rfl⟩ := j.surjective k
  fin_cases k <;> simp <;> field_simp <;> ring

theorem fs_change_chart (i j : Order) (z v : Patch) (hz : point i z ∈ patch j) :
    let y := changeCoord i j z
    let D := fderiv ℂ (changeCoord i j) z
    omega y (D v) (I • D v) = omega z v (I • v) := by
  dsimp only
  rw [← metric_lift j, ← metric_lift i z, liftD_normalized _ _ _ _ hz,normalized _ _ _ hz]
  exact homogeneous_invariant _ _ _ _ (inv_ne_zero ((mk_mem j _ _).mp hz))

theorem omega_invariant (z u v : Patch) : omega z (I • u) (I • v) = omega z u v := by
  have h (w : Patch) : cov z (I • w) = I * cov z w := by
    simp [cov_eval,smul_eq_mul]
    ring
  rw [omega_eval,omega_eval,h,h]
  simp [Bochner.ProductLine.area_eval,smul_eq_mul]
  ring

theorem polarize (z u v : Patch) :
    omega z (u + I • v) (I • (u + I • v)) =
      omega z u (I • u) + omega z v (I • v) - 2 * omega z u v := by
  rw [smul_add, smul_smul, I_mul_I, neg_one_smul, map_add (omega z), LinearMap.add_apply,
    map_add, map_add, map_neg, map_neg, omega_invariant,
    ← (omega_alt z).neg u v, ← (omega_alt z).neg v (I • v)]
  ring

/-- Change of affine charts for the two-form, including non-coordinate tangent vectors. -/
theorem omega_change_chart (i j : Order) (z u v : Patch) (hz : point i z ∈ patch j) :
    let y := changeCoord i j z
    let D := fderiv ℂ (changeCoord i j) z
    omega y (D u) (D v) = omega z u v := by
  have h := fs_change_chart i j z (u + I • v) hz
  dsimp only at h ⊢
  rw [map_add (fderiv ℂ (changeCoord i j) z),map_smul (fderiv ℂ (changeCoord i j) z),polarize, polarize,fs_change_chart _ _ _ _ hz,
    fs_change_chart _ _ _ _ hz] at h
  linarith

end NonlinearBKNMorphism.Subexamples.Conic.Projective
