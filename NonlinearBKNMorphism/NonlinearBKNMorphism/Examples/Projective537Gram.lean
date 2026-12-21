import NonlinearBKNMorphism.Examples.Projective537Volume
import NonlinearBKNMorphism.Examples.Projective537Vertical
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# §5.37 – the Fubini–Study Gram determinant

In the affine chart [1:z], subtract the line component of the derivative
(0,u). The vertical dual Chern form computed on these representatives
determines a Hermitian matrix whose determinant yields the chart density.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Projective537.Affine

open scoped InnerProductSpace ComplexConjugate

variable {k : ℕ}

def scale (z : Model k) : ℝ := 1 + ‖z‖^2

theorem scale_pos (z : Model k) : 0 < scale z := by unfold scale; positivity

theorem scale_ne (z : Model k) : (scale z : ℂ) ≠ 0 := by
  exact_mod_cast (scale_pos z).ne'

theorem norm_representative (z : Model k) : ‖representative z‖^2 = scale z := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [representative, scale]

def direction (u : Model k) : Ambient k := WithLp.toLp 2 ((0 : ℂ),u)

/-- Orthogonal representative of an affine tangent vector. -/
def tangent (z u : Model k) : Ambient k :=
  direction u - (⟪z,u⟫_ℂ / scale z) • representative z

theorem direction_pair (z u : Model k) :
    ⟪representative z, direction u⟫_ℂ = ⟪z,u⟫_ℂ := by
  rw [WithLp.prod_inner_apply]
  change ⟪(1 : ℂ), (0 : ℂ)⟫_ℂ + ⟪z,u⟫_ℂ = _
  rw [inner_zero_right, zero_add]

theorem tangent_orthogonal (z u : Model k) :
    ⟪representative z, tangent z u⟫_ℂ = 0 := by
  have he : ⟪representative z, representative z⟫_ℂ = (scale z : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    change (‖representative z‖ : ℂ)^2 = _
    rw [← Complex.ofReal_pow, norm_representative]
  rw [tangent, inner_sub_right, direction_pair, inner_smul_right, he,
    div_mul_cancel₀ _ (scale_ne z), sub_self]

theorem tangent_inner (z u v : Model k) :
    ⟪tangent z u, tangent z v⟫_ℂ =
      ⟪u,v⟫_ℂ - (⟪z,v⟫_ℂ / scale z) * ⟪u,z⟫_ℂ := by
  have h₁ : ⟪direction u, direction v⟫_ℂ = ⟪u,v⟫_ℂ := by
    rw [WithLp.prod_inner_apply]
    change ⟪(0 : ℂ), (0 : ℂ)⟫_ℂ + ⟪u,v⟫_ℂ = _
    rw [inner_zero_right, zero_add]
  have h₂ : ⟪direction u, representative z⟫_ℂ = ⟪u,z⟫_ℂ := by
    rw [← inner_conj_symm, direction_pair, inner_conj_symm]
  rw [tangent, inner_sub_left, inner_smul_left, tangent_orthogonal,
    mul_zero, sub_zero, tangent, inner_sub_right, h₁, inner_smul_right, h₂]

/-- The Fubini–Study Hermitian tensor on the affine chart. -/
def metric (z u v : Model k) : ℂ :=
  ⟪tangent z u, tangent z v⟫_ℂ / ((Real.pi : ℂ) * scale z)

def gram (z : Model k) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of (fun i j => metric z (EuclideanSpace.basisFun (Fin k) ℂ i)
    (EuclideanSpace.basisFun (Fin k) ℂ j))

theorem gram_rank_one (z : Model k) :
    gram z = ((Real.pi : ℂ) * scale z)⁻¹ •
      (1 + Matrix.replicateCol Unit ((-(scale z : ℂ)⁻¹) • z.ofLp) *
        Matrix.replicateRow Unit (star z.ofLp)) := by
  let b := EuclideanSpace.basisFun (Fin k) ℂ
  have he (i : Fin k) : ⟪b i, z⟫_ℂ = z i := by
    rw [← b.repr_apply_apply]
    rfl
  ext i j
  change metric z (b i) (b j) = _
  rw [metric, tangent_inner, b.inner_eq_ite, he, ← inner_conj_symm z (b j), he]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.one_apply,
    Matrix.mul_apply, Fintype.sum_unique, Matrix.replicateCol_apply,
    Matrix.replicateRow_apply, Pi.smul_apply, Pi.star_apply, starRingEnd_apply]
  ring

theorem gram_det (z : Model k) :
    (gram z).det = ((Real.pi : ℂ)^k * (scale z : ℂ)^(k+1))⁻¹ := by
  rw [gram_rank_one, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul,
    dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
  have hs : (scale z : ℂ) = 1 + (‖z‖ : ℂ)^2 := by
    simp only [scale, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
  have he : 1 + -(scale z : ℂ)⁻¹ * (‖z‖ : ℂ)^2 = (scale z : ℂ)⁻¹ := by
    have hn := scale_ne z
    field_simp
    rw [hs]
    ring
  change _ * (1 + -(scale z : ℂ)⁻¹ * (‖z‖ : ℂ)^2) = _
  rw [he, mul_inv, mul_pow, inv_pow, inv_pow, pow_succ, mul_inv, mul_inv]
  ring

/-- No k! is divided out of the exterior power. -/
theorem density_gram (z : Model k) :
    (density z : ℂ) = k.factorial * (gram z).det := by
  rw [gram_det]
  simp only [density, scale, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_one, div_eq_mul_inv]

variable {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] (e : Ambient k ≃ₗᵢ[ℂ] E)
  (A : Gauge B E) {x : B}

/-- The tensor above has imaginary part the vertical dual curvature. -/
theorem metric_im (h : DifferentiableAt ℝ A x) (z u v : Model k) :
    (metric z u v).im =
      chernForm ((-1 : ℝ) • coefficient A) (x,e (representative z))
        (0,e (tangent z u)) (0,e (tangent z v)) := by
  rw [vertical_fs A h ((map_ne_zero_iff e e.injective).mpr (representative_ne_zero z))
    _ _ (by rw [e.inner_map_map, tangent_orthogonal])
    (by rw [e.inner_map_map, tangent_orthogonal]), e.inner_map_map, e.norm_map,
    norm_representative]
  rw [metric, ← Complex.ofReal_mul, div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv]

theorem metric_re (h : DifferentiableAt ℝ A x) (z u v : Model k) :
    (metric z u v).re =
      chernForm ((-1 : ℝ) • coefficient A) (x,e (representative z))
        (0,e (tangent z u)) (0,Complex.I • e (tangent z v)) := by
  rw [vertical_fs A h ((map_ne_zero_iff e e.injective).mpr (representative_ne_zero z))
    _ _ (by rw [e.inner_map_map, tangent_orthogonal])
    (by rw [inner_smul_right, e.inner_map_map, tangent_orthogonal, mul_zero]),
    inner_smul_right, Complex.I_mul_im, e.inner_map_map, e.norm_map, norm_representative]
  rw [metric, ← Complex.ofReal_mul, div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]


open scoped Topology LinearAlgebra.Projectivization

private def derivative : Model k →L[ℂ] Ambient k :=
  (WithLp.linearEquiv 2 ℂ (ℂ × Model k)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ ℂ (Model k))

private theorem affine_eq (z : Model k) :
    representative z = representative 0 + derivative z := by
  apply WithLp.ofLp_injective 2
  change ((1 : ℂ), z) = (1 + 0, (0 : Model k) + z)
  simp

private def correction (z : Model k) : Model k →L[ℂ] ℂ :=
  (-(scale z : ℂ)⁻¹) • innerSL ℂ z

private def change (z y : Model k) : ℂ := 1 - correction z z + correction z y

private theorem change_at (z : Model k) : change z z = 1 := sub_add_cancel _ _

/-- A local holomorphic representative with derivative perpendicular to the line
at the chosen chart point. -/
def localRep (z y : Model k) : E := e (change z y • representative y)

theorem localRep_at (z : Model k) : localRep e z z = e (representative z) := by
  rw [localRep, change_at, one_smul]

theorem localRep_projects (z : Model k) :
    ∀ᶠ y in 𝓝 z, ∃ h : localRep e z y ≠ 0,
      Projectivization.mk ℂ (localRep e z y) h = point e y := by
  have h : Continuous (change z) := by unfold change; fun_prop
  have h₀ : change z z ≠ 0 := by rw [change_at]; exact one_ne_zero
  filter_upwards [h.continuousAt.eventually_ne h₀] with y hy
  refine ⟨(map_ne_zero_iff e e.injective).mpr (smul_ne_zero hy (representative_ne_zero y)), ?_⟩
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨change z y, (e.map_smul _ _).symm⟩

theorem localRep_holomorphic (z : Model k) : Differentiable ℂ (localRep e z) := by
  intro y
  have hd : HasFDerivAt representative derivative y := by
    have he : representative (k := k) = fun x => representative 0 + derivative x :=
      funext affine_eq
    rw [he]
    exact derivative.hasFDerivAt.const_add _
  have hc : HasFDerivAt (change z) (correction z) y :=
    (correction z).hasFDerivAt.const_add _
  exact (e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp y
    (hc.fun_smul hd)).differentiableAt

theorem localRep_derivative (z u : Model k) :
    fderiv ℝ (localRep e z) z u = e (tangent z u) := by
  have hd : HasFDerivAt representative derivative z := by
    have he : representative (k := k) = fun y => representative 0 + derivative y :=
      funext affine_eq
    rw [he]
    exact derivative.hasFDerivAt.const_add _
  have hc : HasFDerivAt (change z) (correction z) z :=
    (correction z).hasFDerivAt.const_add _
  have hr := (e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
    (hc.fun_smul hd)).restrictScalars ℝ
  refine (DFunLike.congr_fun hr.fderiv u).trans ?_
  change e (change z z • direction u + (correction z u) • representative z) = _
  rw [change_at, one_smul, correction, smul_apply, smul_eq_mul]
  change e (direction u + (-(scale z : ℂ)⁻¹ * ⟪z,u⟫_ℂ) • representative z) = _
  rw [neg_mul, mul_comm, neg_smul, ← sub_eq_add_neg, ← div_eq_mul_inv]
  rfl


/-- Hermitian coefficients read directly off the actual dual Chern form
using the local chart representative. -/
def curvatureGram (x : B) (z : Model k) : Matrix (Fin k) (Fin k) ℂ :=
  let b := EuclideanSpace.basisFun (Fin k) ℂ
  let w := fun i => fderiv ℝ (localRep e z) z (b i)
  let Ω := chernForm ((-1 : ℝ) • coefficient A) (x,localRep e z z)
  Matrix.of (fun i j => (Ω (0,w i) (0,Complex.I • w j) : ℂ) +
    (Ω (0,w i) (0,w j) : ℂ) * Complex.I)

theorem curvatureGram_eq (h : DifferentiableAt ℝ A x) (z : Model k) :
    curvatureGram e A x z = gram z := by
  apply Matrix.ext
  intro i j
  simp only [curvatureGram, Matrix.of_apply, localRep_derivative, localRep_at,
    ← metric_re e A h, ← metric_im e A h, Complex.re_add_im, gram]

theorem density_curvature (h : DifferentiableAt ℝ A x) (z : Model k) :
    (density z : ℂ) = k.factorial * (curvatureGram e A x z).det := by
  rw [curvatureGram_eq e A h, density_gram]


open MeasureTheory
variable [MeasurableSpace (ℙ ℂ E)] [BorelSpace (ℙ ℂ E)]

/-- The pushforward of the volume read from dual Chern curvature in a chart. -/
def curvatureVolume (x : B) : Measure (ℙ ℂ E) :=
  (volume.withDensity (fun z => ENNReal.ofReal
    ((k.factorial : ℂ) * (curvatureGram e A x z).det).re)).map (point e)

omit [BorelSpace (ℙ ℂ E)] in
theorem curvatureVolume_eq (h : DifferentiableAt ℝ A x) :
    curvatureVolume e A x = fsVolume e := by
  unfold curvatureVolume fsVolume affineVolume
  simp only [← density_curvature e A h, Complex.ofReal_re]

theorem curvatureVolume_normalized (h : DifferentiableAt ℝ A x) :
    IsProbabilityMeasure (curvatureVolume e A x) := by
  rw [curvatureVolume_eq e A h]
  infer_instance

theorem curvatureVolume_independent (d : Ambient k ≃ₗᵢ[ℂ] E) (A' : Gauge B E)
    (h : DifferentiableAt ℝ A x) (h' : DifferentiableAt ℝ A' x) :
    curvatureVolume e A x = curvatureVolume d A' x := by
  rw [curvatureVolume_eq e A h, curvatureVolume_eq d A' h', fsVolume_independent e d]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    [MeasurableSpace (ℙ ℂ F)] [BorelSpace (ℙ ℂ F)]

/-- The integrated formula with the volume of each projective fiber defined
from the dual tautological Chern form, including dimension zero. -/
theorem degree_curvature {S : Type*} [MeasurableSpace S] [Module ℂ B] {n l : ℕ}
    (δ : Measure S) (β : S → Module.Basis (Fin n) ℂ B)
    (D : S → Gauge B E) (i : S → F →ₗᵢ[ℂ] E)
    (b : S → Ambient l ≃ₗᵢ[ℂ] E) (c : S → Ambient k ≃ₗᵢ[ℂ] F)
    (h : ∀ s, DifferentiableAt ℝ (D s) 0)
    (hE : Integrable (fun s => Bochner.contraction (β s) (firstChern (D s) 0)) δ)
    (hF : Integrable (fun s => Bochner.contraction (β s)
      (firstChern (induced (D s) (i s)) 0)) δ) :
    Bochner.degree δ β (fun s a d => ∫ p, (includedForm (D s) (i s) 0 a d p -
        ∫ q, lineForm (D s) 0 a d q ∂curvatureVolume (b s) (D s) 0)
      ∂curvatureVolume (c s) (induced (D s) (i s)) 0) =
      Bochner.degree δ β (fun s => firstChern (D s) 0) / Module.finrank ℂ E -
      Bochner.degree δ β (fun s => firstChern (induced (D s) (i s)) 0) /
        Module.finrank ℂ F := by
  refine Eq.trans ?_ (degree δ β D i b c h hE hF)
  apply congrArg (Bochner.degree δ β)
  funext s a d
  rw [curvatureVolume_eq _ _ (induced_differentiable _ _ (h s)), curvatureVolume_eq _ _ (h s)]

end NonlinearBKNMorphism.Subbundles.Projective537.Affine
