import NonlinearBKNMorphism.Examples.Subfibrations.ProjectiveConic

/-!
# The Fubini–Study comoment on the projective plane

The Hamiltonian for a real diagonal weight is a homogeneous function of
degree zero. On every affine chart its derivative is minus contraction
with the rotation field. These fields commute and are isotropic. The
product horizontal derivative agrees with the comoment of the bracket,
including when the weights vary with the base. A local primitive proves
closedness of the explicit two-form.
-/

noncomputable section
open scoped LinearAlgebra.Projectivization Manifold Topology ComplexConjugate ContDiff
open Set Filter Topology Projectivization MeasureTheory Complex

namespace NonlinearBKNMorphism.Subexamples.Conic.Projective

open Bochner.ProductLine

def g (z : Patch) : ℝ := 1 + ‖z.1‖^2 + ‖z.2‖^2
theorem g_pos (z : Patch) : 0 < g z := by unfold g; positivity

def cov (z : Patch) : Patch →ₗ[ℝ] ℂ :=
  (conj z.1) • LinearMap.fst ℝ ℂ ℂ + (conj z.2) • LinearMap.snd ℝ ℂ ℂ

theorem cov_eval (z v : Patch) : cov z v = conj z.1 * v.1 + conj z.2 * v.2 := rfl

def omega (z : Patch) : Patch →ₗ[ℝ] Patch →ₗ[ℝ] ℝ :=
  (g z ^ 2)⁻¹ • (g z •
    (Bochner.ProductLine.area.compl₁₂ (LinearMap.fst ℝ ℂ ℂ) (LinearMap.fst ℝ ℂ ℂ) +
     Bochner.ProductLine.area.compl₁₂ (LinearMap.snd ℝ ℂ ℂ) (LinearMap.snd ℝ ℂ ℂ)) -
    Bochner.ProductLine.area.compl₁₂ (cov z) (cov z))

theorem omega_eval (z v w : Patch) :
    omega z v w = (g z * (Bochner.ProductLine.area v.1 w.1 + Bochner.ProductLine.area v.2 w.2)
      - Bochner.ProductLine.area (cov z v) (cov z w)) / (g z)^2 := by
  rw [div_eq_inv_mul]
  rfl

theorem omega_alt (z : Patch) : (omega z).IsAlt := by
  intro v
  rw [omega_eval, area_alt v.1, area_alt v.2, area_alt (cov z v)]
  simp

theorem omega_metric (z v : Patch) :
    omega z v (I • v) = fs z.1 z.2 v.1 v.2 := by
  have h : cov z (I • v) = I * cov z v := by
    simp [cov_eval, smul_eq_mul]
    ring
  rw [omega_eval,h,DegreeChange.area_complex]
  change (g z * (Bochner.ProductLine.area _ (I * v.1) + Bochner.ProductLine.area _ (I * v.2))
    - _) / _ = _
  rw [DegreeChange.area_complex,DegreeChange.area_complex]
  rfl

def rotation (a b : ℝ) (z : Patch) : Patch :=
  (I * (a * z.1), I * (b * z.2))

def mass (a b : ℝ) (z : Patch) : ℝ := a * ‖z.1‖^2 + b * ‖z.2‖^2

def potential (c a b : ℝ) (z : Patch) : ℝ := c / 2 + mass a b z / (2 * g z)

theorem cov_rot (a b : ℝ) (z : Patch) :
    cov z (rotation a b z) = I * (mass a b z : ℂ) := by
  simp only [cov_eval, rotation, mass, ofReal_add, ofReal_mul, ofReal_pow, ← Complex.conj_mul']
  ring

theorem inner_formula (z v : ℂ) : inner ℝ z v = (conj z * v).re := by
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply']
  rfl

theorem area_rot (a : ℝ) (z v : ℂ) :
    Bochner.ProductLine.area (I * (a * z)) v = -(a * inner ℝ z v) := by
  simp [Bochner.ProductLine.area_eval]
  ring

theorem omega_rotation (a b : ℝ) (z v : Patch) :
    -omega z (rotation a b z) v =
      (g z * (a * inner ℝ z.1 v.1 + b * inner ℝ z.2 v.2)
      - mass a b z * (inner ℝ z.1 v.1 + inner ℝ z.2 v.2)) / g z ^ 2 := by
  rw [omega_eval, cov_rot a b z]
  simp only [rotation, Bochner.ProductLine.area_eval, inner_formula, cov_eval]
  simp
  ring

theorem potential_smooth (c a b : ℝ) : ContDiff ℝ ∞ (potential c a b) := by
  have h₁ : ContDiff ℝ ∞ (fun z : Patch ↦ ‖z.1‖^2) := ContDiff.norm_sq (𝕜 := ℝ) contDiff_fst
  have h₂ : ContDiff ℝ ∞ (fun z : Patch ↦ ‖z.2‖^2) := ContDiff.norm_sq (𝕜 := ℝ) contDiff_snd
  have hm : ContDiff ℝ ∞ (mass a b) :=
    (contDiff_const.mul h₁).add (contDiff_const.mul h₂)
  have hg : ContDiff ℝ ∞ g := (contDiff_const.add h₁).add h₂
  exact contDiff_const.add (hm.div (contDiff_const.mul hg)
    (fun z ↦ mul_ne_zero (by norm_num) (g_pos z).ne'))

theorem hamiltonian_local (c a b : ℝ) (z : Patch) :
    Products.IsHamiltonian (omega z) (potential c a b) (rotation a b z) z := by
  have hd := (potential_smooth c a b).differentiable (by simp) z
  refine ⟨hd,?_⟩
  intro v
  let q (t : ℝ) := z + t • v
  have hq : HasDerivAt q v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have h₁ : HasDerivAt (fun t ↦ ‖(q t).1‖^2) (2 * inner ℝ z.1 v.1) 0 := by
    have h : HasDerivAt (fun t ↦ (q t).1) v.1 0 := hasFDerivAt_fst.comp_hasDerivAt _ hq
    simpa [q] using h.norm_sq
  have h₂ : HasDerivAt (fun t ↦ ‖(q t).2‖^2) (2 * inner ℝ z.2 v.2) 0 := by
    have h : HasDerivAt (fun t ↦ (q t).2) v.2 0 := hasFDerivAt_snd.comp_hasDerivAt _ hq
    simpa [q] using h.norm_sq
  have hn : 2 * g z ≠ 0 := mul_ne_zero (by norm_num) (g_pos z).ne'
  have hm := (h₁.const_mul a).add (h₂.const_mul b)
  have hg := ((h₁.const_add 1).add h₂).const_mul 2
  have hp := (hm.div hg (by simpa [q, g] using hn)).const_add (c/2)
  have hq₀ : q 0 = z := by simp [q]
  have hf : HasFDerivAt (potential c a b) (fderiv ℝ (potential c a b) z) (q 0) :=
    hq₀.symm ▸ hd.hasFDerivAt
  rw [omega_rotation, (hf.comp_hasDerivAt _ hq).unique hp]
  simp only [Pi.add_apply, hq₀, mass, g]
  field_simp

abbrev Weight := Fin 3 → ℝ

def homogeneous (d : Weight) (w : Rep) :=
  (∑ i, d i * ‖w i‖^2) / (2 * ∑ i, ‖w i‖^2)

/-- The global Hamiltonian is constant on every punctured complex line. -/
def moment (d : Weight) (p : Plane) := homogeneous d p.rep

theorem moment_mk (d : Weight) (w : Rep) (hw : w ≠ 0) :
    moment d (Projectivization.mk ℂ w hw) = homogeneous d w := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ w hw
  unfold moment homogeneous
  rw [← ha]
  have h : ‖(a : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr a.ne_zero
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  simp_rw [mul_left_comm (d _) (‖(a : ℂ)‖^2), ← Finset.mul_sum, mul_left_comm (2 : ℝ)]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 h)

def relative (d : Weight) (i : Order) (k : Fin 3) := d (i k) - d (i 0)

theorem moment_chart (d : Weight) (i : Order) (z : Patch) :
    moment d (point i z) =
      potential (d (i 0)) (relative d i 1) (relative d i 2) z := by
  rw [point,moment_mk,homogeneous,← Equiv.sum_comp i,← Equiv.sum_comp i (fun k ↦ ‖lift i z k‖^2)]
  simp only [Fin.sum_univ_three,
    lift₀,lift₁,lift₂,norm_one,one_pow,mul_one,potential,mass,g,relative]
  field_simp
  ring

/-- Coefficients of the circle fields on every affine chart. -/
def field (d : Weight) (i : Order) := rotation (relative d i 1) (relative d i 2)

theorem moment_hamiltonian (d : Weight) (i : Order) (z : Patch) :
    Products.IsHamiltonian (omega z) (moment d ∘ point i) (field d i z) z := by
  rw [show moment d ∘ point i = _ from funext (moment_chart d i)]
  exact hamiltonian_local _ _ _ _

theorem moment_smooth (d : Weight) (i : Order) : ContDiff ℝ ∞ (moment d ∘ point i) := by
  rw [show moment d ∘ point i = _ from funext (moment_chart d i)]
  exact potential_smooth _ _ _

def comoment : Weight →ₗ[ℝ] (Plane → ℝ) where
  toFun := moment
  map_add' a b := by
    funext p
    simp [moment, homogeneous, add_mul, Finset.sum_add_distrib, add_div]
  map_smul' t a := by
    funext p
    simp [moment, homogeneous, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

def diagonal (a b : ℝ) : Patch →L[ℝ] Patch :=
  ((I * a) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod
    ((I * b) • ContinuousLinearMap.snd ℝ ℂ ℂ)

theorem diagonal_apply (a b : ℝ) (z : Patch) : diagonal a b z = rotation a b z := by
  simp [diagonal,rotation,smul_eq_mul,mul_assoc]

theorem field_deriv (d : Weight) (i : Order) (z : Patch) :
    fderiv ℝ (field d i) z = diagonal (relative d i 1) (relative d i 2) := by
  rw [field, ← funext (diagonal_apply _ _)]
  exact ContinuousLinearMap.fderiv _

theorem field_bracket (d e : Weight) (i : Order) :
    VectorField.lieBracket ℝ (field d i) (field e i) = 0 := by
  funext z
  rw [VectorField.lieBracket, field_deriv, field_deriv, diagonal_apply, diagonal_apply]
  apply sub_eq_zero.mpr
  ext <;> simp [field,rotation] <;> ring

theorem equivariant (d e : Weight) (i : Order) (z : Patch) :
    omega z (field d i z) (field e i z) = comoment 0 (point i z) := by
  rw [map_zero]
  apply neg_eq_zero.mp
  rw [field,field,omega_rotation]
  simp [rotation, Complex.mul_re, Complex.mul_im]
  left
  ring

def comomentAt (p : Plane) : Weight →L[ℝ] ℝ :=
  ((LinearMap.proj p).comp comoment).toContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : E} {ξ : E → Weight}

theorem parallel (hξ : DifferentiableAt ℝ ξ s) (p : Plane) (v : E) :
    fderiv ℝ (fun b ↦ moment (ξ b) p) s v = moment (fderiv ℝ ξ s v) p := by
  change fderiv ℝ ((comomentAt p) ∘ ξ) s v = _
  rw [fderiv_comp _ (comomentAt p).differentiableAt hξ, (comomentAt p).fderiv]
  rfl

def vertical (i : Order) (ξ : E → Weight) (q : E × Patch) : E × Patch :=
  (0, field (ξ q.1) i q.2)

theorem vertical_differentiable (hξ : DifferentiableAt ℝ ξ s) (i : Order) (z : Patch) :
    DifferentiableAt ℝ (vertical i ξ) (s,z) := by
  have h (k : Fin 3) : DifferentiableAt ℝ (fun q : E × Patch ↦ ξ q.1 k) (s,z) :=
    (differentiableAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 ↦ ℝ) k _).comp (s,z)
      (hξ.comp (s,z) differentiableAt_fst)
  have hr (k : Fin 3) : DifferentiableAt ℝ
      (fun q : E × Patch ↦ (relative (ξ q.1) i k : ℂ)) (s,z) :=
    Complex.ofRealCLM.differentiableAt.comp _ ((h (i k)).sub (h (i 0)))
  exact (differentiableAt_const (0:E)).prodMk
    (((differentiableAt_const I).mul ((hr 1).mul (differentiableAt_fst.comp _ differentiableAt_snd))).prodMk
      ((differentiableAt_const I).mul ((hr 2).mul (differentiableAt_snd.comp _ differentiableAt_snd))))

def evaluation (i : Order) (z : Patch) : Weight →L[ℝ] Patch :=
  LinearMap.toContinuousLinearMap {
    toFun := fun d ↦ field d i z
    map_add' := by
      intro d e
      apply Prod.ext <;> simp [field,relative,rotation] <;> ring
    map_smul' := by
      intro a d
      apply Prod.ext <;> simp [field,relative,rotation, Complex.real_smul] <;> ring }

theorem bracket_horizontal (hξ : DifferentiableAt ℝ ξ s) (i : Order) (z : Patch) (v : E) :
    VectorField.lieBracket ℝ (fun _ ↦ (v,0)) (vertical i ξ) (s,z) =
      (0,field (fderiv ℝ ξ s v) i z) := by
  let ins : E → E × Patch := fun b ↦ (b,z)
  have hi : HasFDerivAt ins ((ContinuousLinearMap.id ℝ E).prod 0) s :=
    (hasFDerivAt_id s).prodMk (hasFDerivAt_const z s)
  have hl := (vertical_differentiable hξ i z).hasFDerivAt.comp s hi
  have hr := (hasFDerivAt_const (0:E) s).prodMk
    ((evaluation i z).hasFDerivAt.comp s hξ.hasFDerivAt)
  have he := DFunLike.congr_fun (hl.unique hr) v
  unfold VectorField.lieBracket
  rw [(hasFDerivAt_const (v,(0:Patch)) (s,z)).fderiv, zero_apply,sub_zero]
  exact he

def euclidean : Patch →ₗ[ℝ] Patch →ₗ[ℝ] ℝ :=
  Bochner.ProductLine.area.compl₁₂ (LinearMap.fst ℝ ℂ ℂ) (LinearMap.fst ℝ ℂ ℂ) +
  Bochner.ProductLine.area.compl₁₂ (LinearMap.snd ℝ ℂ ℂ) (LinearMap.snd ℝ ℂ ℂ)

def radial : Patch →L[ℝ] Patch [⋀^Fin 1]→L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ Patch ℝ (0 : Fin 1)
      ((euclidean z).toContinuousLinearMap)
    map_add' := by
      intro x y
      ext v
      change euclidean (x+y) (v 0) = euclidean x (v 0) + euclidean y (v 0)
      simp
    map_smul' := by
      intro a x
      ext v
      change euclidean (a • x) (v 0) = a • euclidean x (v 0)
      simp }

def primitiveFS (z : Patch) : Patch [⋀^Fin 1]→L[ℝ] ℝ :=
  (2 * g z)⁻¹ • radial z

theorem primitive_smooth : ContDiff ℝ ∞ primitiveFS := by
  have h₁ : ContDiff ℝ ∞ (fun z : Patch ↦ ‖z.1‖^2) := ContDiff.norm_sq (𝕜 := ℝ) contDiff_fst
  have h₂ : ContDiff ℝ ∞ (fun z : Patch ↦ ‖z.2‖^2) := ContDiff.norm_sq (𝕜 := ℝ) contDiff_snd
  have hg : ContDiff ℝ ∞ g := (contDiff_const.add h₁).add h₂
  exact ((contDiff_const.mul hg).inv (fun z ↦ mul_ne_zero (by norm_num) (g_pos z).ne')).smul
    radial.contDiff

theorem primitive_eval (z : Patch) (v : Fin 1 → Patch) :
    primitiveFS z v = euclidean z (v 0) / (2*g z) := by
  rw [div_eq_inv_mul]
  rfl

theorem fs_closed : extDeriv (extDeriv primitiveFS) = 0 :=
  extDeriv_extDeriv primitive_smooth (by simp)

theorem primitive_direction (z u : Patch) (v : Fin 1 → Patch) :
    fderiv ℝ (fun p ↦ primitiveFS p v) z u =
      (euclidean u (v 0) * (2 * g z) - euclidean z (v 0) *
        (2 * (2 * inner ℝ z.1 u.1 + 2 * inner ℝ z.2 u.2))) / (2 * g z)^2 := by
  let q (t : ℝ) := z + t • u
  have hq : HasDerivAt q u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add z
  have h₁ : HasDerivAt (fun t ↦ ‖(q t).1‖^2) (2 * inner ℝ z.1 u.1) 0 := by
    have h : HasDerivAt (fun t ↦ (q t).1) u.1 0 := hasFDerivAt_fst.comp_hasDerivAt _ hq
    simpa [q] using h.norm_sq
  have h₂ : HasDerivAt (fun t ↦ ‖(q t).2‖^2) (2 * inner ℝ z.2 u.2) 0 := by
    have h : HasDerivAt (fun t ↦ (q t).2) u.2 0 := hasFDerivAt_snd.comp_hasDerivAt _ hq
    simpa [q] using h.norm_sq
  have hg := ((h₁.const_add 1).add h₂).const_mul 2
  have hn : 2 * g z ≠ 0 := mul_ne_zero (by norm_num) (g_pos z).ne'
  let A := (euclidean.flip (v 0)).toContinuousLinearMap
  have hq₀ : q 0 = z := by simp [q]
  have ha := A.hasFDerivAt.comp_hasDerivAt _ hq
  have hp := ha.div hg (by simpa [q,g] using hn)
  have hd : DifferentiableAt ℝ (fun p ↦ primitiveFS p v) z :=
    (ContinuousAlternatingMap.apply ℝ Patch ℝ v).differentiableAt.comp _
      (primitive_smooth.differentiable (by simp) _)
  have hf : HasFDerivAt (fun p ↦ primitiveFS p v) (fderiv ℝ (fun p ↦ primitiveFS p v) z) (q 0) :=
    hq₀.symm ▸ hd.hasFDerivAt
  have hl := hf.comp_hasDerivAt _ hq
  rw [show ((fun p ↦ primitiveFS p v) ∘ q) = fun t ↦ A (q t) / (2 * g (q t)) from
    funext fun t ↦ primitive_eval (q t) v] at hl
  rw [hl.unique hp]
  simp only [Function.comp_apply,Pi.add_apply,hq₀,g]
  rfl

theorem fs_exact (z u v : Patch) :
    extDeriv primitiveFS z ![u,v] = omega z u v := by
  rw [extDeriv_apply (primitive_smooth.differentiable (by simp) _), Fin.sum_univ_two,
    primitive_direction, primitive_direction]
  change ((-1:ℤ)^0) • ((euclidean u v * (2 * g z) - euclidean z v *
        (2 * (2 * inner ℝ z.1 u.1 + 2 * inner ℝ z.2 u.2))) / (2 * g z)^2) +
      ((-1 : ℤ)^1) • ((euclidean v u * (2 * g z) - euclidean z u *
        (2 * (2 * inner ℝ z.1 v.1 + 2 * inner ℝ z.2 v.2))) / (2 * g z)^2) = _
  rw [omega_eval, pow_zero, pow_one, one_smul, neg_smul, one_smul]
  have hg := (g_pos z).ne'
  field_simp
  have e (x y : Patch) : euclidean x y =
      Bochner.ProductLine.area x.1 y.1 + Bochner.ProductLine.area x.2 y.2 := rfl
  simp only [e,Bochner.ProductLine.area_eval,cov_eval,inner_formula]
  simp
  ring

theorem fs_plucker (z v : Patch) :
    g z * (‖v.1‖^2 + ‖v.2‖^2) - ‖cov z v‖^2 =
      ‖v.1‖^2 + ‖v.2‖^2 + ‖z.1 * v.2 - z.2 * v.1‖^2 := by
  simp only [g,cov_eval, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem omega_positive (z v : Patch) (hv : v ≠ 0) :
    0 < omega z v (I • v) := by
  rw [omega_metric]
  change 0 < (g z * (‖v.1‖^2 + ‖v.2‖^2) - ‖cov z v‖^2) / g z ^ 2
  rw [fs_plucker]
  have hp : 0 < ‖v.1‖^2 + ‖v.2‖^2 := by
    by_cases h : v.1 = 0
    · have h₂ : v.2 ≠ 0 := fun he ↦ hv (Prod.ext h he)
      positivity
    positivity
  exact div_pos (add_pos_of_pos_of_nonneg hp (sq_nonneg _)) (pow_pos (g_pos z) _)

/-- The horizontal derivative of the potential agrees with the potential
of the vertical bracket for a variable diagonal infinitesimal action. -/
theorem parallel_identity (hξ : DifferentiableAt ℝ ξ s) (i : Order) (z : Patch) (v : E) :
    ∃ d : Weight, VectorField.lieBracket ℝ (fun _ ↦ (v,0)) (vertical i ξ) (s,z) =
      (0,field d i z) ∧
      fderiv ℝ (fun b ↦ moment (ξ b) (point i z)) s v = moment d (point i z) :=
  ⟨_, bracket_horizontal hξ i z v, parallel hξ _ v⟩

end NonlinearBKNMorphism.Subexamples.Conic.Projective
