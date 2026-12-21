import NonlinearBKNMorphism.Geometry.Correspondence.RelativeOperators
import NonlinearBKNMorphism.Geometry.Subfibrations.Cartesian

/-!
# Normal lifts for a submersion with an immersed family of fibers

Use the real derivative relative to the unshifted connection and the
sum of the two Higgs fields. Their type components define all four
operators. No complex linearity of the immersion on the whole source
is imposed. The relative tangent is the actual image of the kernel of
the differential of the projection.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations

open Transgression NonlinearBKNMorphism.Frame

variable {D B E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace TypeParts

private theorem split_scalar (z : ℂ) (w : D) :
    z • w = z.re • w + z.im • (Complex.I • w) := by
  calc
    _ = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) • w := by rw [Complex.re_add_im]
    _ = _ := by
      rw [add_smul, mul_smul, ← IsScalarTower.algebraMap_smul ℂ z.re,
        ← IsScalarTower.algebraMap_smul ℂ z.im]
      rfl

def complexMap (A : D →ₗ[ℝ] E) (h : ∀ v, A (Complex.I • v) = Complex.I • A v) :
    D →ₗ[ℂ] E where
  toFun := A
  map_add' := map_add A
  map_smul' z v := by
    change A (z • v) = z • A v
    rw [split_scalar z v, split_scalar z (A v), map_add, map_smul, map_smul, h]

def conjugateMap (A : D →ₗ[ℝ] E) (h : ∀ v, A (Complex.I • v) = -(Complex.I • A v)) :
    D →ₗ⋆[ℂ] E where
  toFun := A
  map_add' := map_add A
  map_smul' z v := by
    change A (z • v) = (starRingEnd ℂ z) • A v
    rw [split_scalar z v, split_scalar (starRingEnd ℂ z) (A v), map_add, map_smul, map_smul,
      h, Complex.conj_re, Complex.conj_im, neg_smul, smul_neg]

variable (A : D →ₗ[ℝ] E)

def hol : D →ₗ[ℂ] E :=
  complexMap ((2 : ℝ)⁻¹ • (A - Complex.I • A.comp (Complex.I • (LinearMap.id : D →ₗ[ℝ] D))))
    (by
      intro v
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.id_apply, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, smul_neg]
      rw [smul_comm Complex.I, smul_sub Complex.I, smul_smul, Complex.I_mul_I, neg_one_smul]
      simp [add_comm])

def anti : D →ₗ⋆[ℂ] E :=
  conjugateMap ((2 : ℝ)⁻¹ • (A + Complex.I • A.comp (Complex.I • (LinearMap.id : D →ₗ[ℝ] D))))
    (by
      intro v
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.id_apply, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, smul_neg]
      rw [smul_comm Complex.I, smul_add Complex.I, smul_smul, Complex.I_mul_I, neg_one_smul]
      rw [← smul_neg (2 : ℝ)⁻¹, neg_add_rev, neg_neg])

theorem add (v : D) : hol A v + anti A v = A v := by
  change (2 : ℝ)⁻¹ • (A v - Complex.I • A (Complex.I • v)) +
    (2 : ℝ)⁻¹ • (A v + Complex.I • A (Complex.I • v)) = A v
  rw [← smul_add, sub_add_add_cancel, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem rotate (v : D) : Complex.I • (hol A v - anti A v) = A (Complex.I • v) := by
  rw [← add A (Complex.I • v), map_smul, map_smulₛₗ, Complex.conj_I, neg_smul, smul_sub,
    sub_eq_add_neg]

theorem anti_zero (v : D) (h : A (Complex.I • v) = Complex.I • A v) :
    anti A v = 0 := by
  change (2 : ℝ)⁻¹ • (A v + Complex.I • A (Complex.I • v)) = 0
  rw [h, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

end TypeParts

/-- A pointwise model in vertical unitary coordinates. The map A is
the vertical part of the differential and K the total shift. -/
structure RelativeJet (D B E : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedSpace ℂ D] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  π : D →ₗ[ℂ] B
  onto : Function.Surjective π
  A : D →ₗ[ℝ] E
  K : B →ₗ[ℝ] E
  fiber : ∀ v, π v = 0 → A (Complex.I • v) = Complex.I • A v

namespace RelativeJet

variable (J : RelativeJet D B E)

def op : Operators D E where
  p := TypeParts.hol J.A
  q := TypeParts.anti J.A
  t := (TypeParts.hol J.K).comp J.π
  b := (TypeParts.anti J.K).comp J.π

theorem real_part (v : D) : J.op.p v + J.op.q v = J.A v :=
  TypeParts.add J.A v

theorem vertical_part (v : D) (hv : J.π v = 0) : J.op.p v = J.A v := by
  have hq : J.op.q v = 0 := TypeParts.anti_zero J.A v (J.fiber _ hv)
  simpa only [hq, add_zero] using J.real_part v

abbrev tangent := relativeTangent (J.op.p.domRestrict J.π.ker)

theorem tangent_iff (z : E) : z ∈ J.tangent ↔ ∃ v, J.π v = 0 ∧ J.A v = z := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v.val,v.property,(J.vertical_part _ v.property).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨⟨v,hv⟩,J.vertical_part v hv⟩

theorem vertical : J.op.Vertical J.tangent J.π := by
  intro v hv
  refine ⟨⟨⟨v,hv⟩,rfl⟩, ?_, ?_, ?_⟩
  · rw [show J.op.q v = 0 from TypeParts.anti_zero J.A v (J.fiber _ hv)]
    exact J.tangent.zero_mem
  · change TypeParts.hol J.K (J.π v) ∈ J.tangent
    rw [hv,map_zero]
    exact J.tangent.zero_mem
  · change TypeParts.anti J.K (J.π v) ∈ J.tangent
    rw [hv,map_zero]
    exact J.tangent.zero_mem

def lift : B →ₗ[ℂ] D :=
  (J.π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr J.onto)).choose

omit [IsScalarTower ℝ ℂ D] [IsScalarTower ℝ ℂ B] in
theorem projects (r : B) : J.π (J.lift r) = r :=
  LinearMap.congr_fun
    (J.π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr J.onto)).choose_spec r

variable [J.tangent.HasOrthogonalProjection]

def coeff (r : B) := (J.op.projected J.tangent).atVector (J.lift r)

theorem normal_real (r : B) : realA (J.coeff r) = J.tangentᗮ.starProjection (J.A (J.lift r)) := by
  rw [← J.real_part, map_add]
  rfl

theorem normal_imag (r : B) : imagA (J.coeff r) =
    J.tangentᗮ.starProjection (J.A (J.lift (Complex.I • r))) := by
  rw [map_smul, ← TypeParts.rotate, map_smul, map_sub]
  rfl

private theorem correction_exists (r : B) :
    ∃ v, J.π v = 0 ∧ J.A v = J.tangent.starProjection (J.A (J.lift r)) :=
  (J.tangent_iff _).mp (J.tangent.starProjection_apply_mem _)

/-- Subtract the tangential component lifted back through the vertical
differential of the immersion. The construction also works if only
surjectivity onto the tangent image is available. -/
def horizontal (r : B) : D := J.lift r - (J.correction_exists r).choose

theorem horizontal_proj (r : B) : J.π (J.horizontal r) = r := by
  rw [horizontal, map_sub, (J.correction_exists r).choose_spec.1, J.projects, sub_zero]

theorem horizontal_image (r : B) :
    J.A (J.horizontal r) = J.tangentᗮ.starProjection (J.A (J.lift r)) := by
  rw [horizontal, map_sub, (J.correction_exists r).choose_spec.2,
    Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.id_apply]

theorem horizontal_mem (r : B) : J.A (J.horizontal r) ∈ J.tangentᗮ := by
  rw [J.horizontal_image]
  exact J.tangentᗮ.starProjection_apply_mem _

/-- Vanishing of the real, shifted differential in the normal quotient. -/
def Flat : Prop := ∀ v, J.A v - J.K (J.π v) ∈ J.tangent

def Higgs : Prop := ∀ v, J.op.q v ∈ J.tangent ∧ J.op.t v ∈ J.tangent

theorem flat_iff : J.Flat ↔ ∀ v, ((J.op.atVector v).normal J.tangent).IsFlat := by
  have shift (v : D) :
      J.A v - J.K (J.π v) = (J.op.p v - J.op.t v) + (J.op.q v - J.op.b v) := by
    rw [← J.real_part, ← TypeParts.add J.K (J.π v)]
    change J.op.p v + J.op.q v - (J.op.t v + J.op.b v) = _
    abel
  simp only [Flat, shift, Components.normal_flat_iff, Operators.atVector]
  constructor
  · intro h v
    have hI := h (Complex.I • v)
    simp only [map_smul, map_smulₛₗ, Complex.conj_I, neg_smul,
      ← smul_neg, ← smul_sub, ← smul_add, J.tangent.smul_mem_iff Complex.I_ne_zero] at hI
    have e : J.op.p v - J.op.t v - (J.op.q v - J.op.b v) ∈ J.tangent := by
      convert hI using 1
      abel
    have hu := J.tangent.add_mem (h v) e
    have hw := J.tangent.sub_mem (h v) e
    rw [show (J.op.p v - J.op.t v + (J.op.q v - J.op.b v)) +
        (J.op.p v - J.op.t v - (J.op.q v - J.op.b v)) = (2 : ℂ) • (J.op.p v - J.op.t v)
        by rw [two_smul]; abel, J.tangent.smul_mem_iff (by norm_num : (2 : ℂ) ≠ 0)] at hu
    rw [show (J.op.p v - J.op.t v + (J.op.q v - J.op.b v)) -
        (J.op.p v - J.op.t v - (J.op.q v - J.op.b v)) = (2 : ℂ) • (J.op.q v - J.op.b v)
        by rw [two_smul]; abel, J.tangent.smul_mem_iff (by norm_num : (2 : ℂ) ≠ 0)] at hw
    exact ⟨hu,hw⟩
  · exact fun h v => J.tangent.add_mem (h v).1 (h v).2

theorem higgs_iff : J.Higgs ↔ ∀ v, ((J.op.atVector v).normal J.tangent).IsHiggs := by
  simp only [Higgs, Components.normal_higgs_iff, Operators.atVector]

variable {n : ℕ} (f : Module.Basis (Fin n) ℂ D)

theorem flat_frame : J.Flat ↔ ∀ i, ((J.op.atVector (f i)).normal J.tangent).IsFlat := by
  rw [J.flat_iff]
  refine ⟨fun h i => h _, fun h v => ?_⟩
  change ((J.op.projected J.tangent).atVector v).IsFlat
  change ∀ i, ((J.op.projected J.tangent).atVector (f i)).IsFlat at h
  rw [← f.sum_repr v]
  simp only [Components.IsFlat, Operators.atVector, map_sum, map_smul, map_smulₛₗ] at *
  exact ⟨Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (h i).1,
    Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (h i).2⟩

theorem higgs_frame : J.Higgs ↔ ∀ i, ((J.op.atVector (f i)).normal J.tangent).IsHiggs := by
  rw [J.higgs_iff]
  refine ⟨fun h i => h _, fun h v => ?_⟩
  change ((J.op.projected J.tangent).atVector v).IsHiggs
  change ∀ i, ((J.op.projected J.tangent).atVector (f i)).IsHiggs at h
  rw [← f.sum_repr v]
  simp only [Components.IsHiggs, Operators.atVector, map_sum, map_smul, map_smulₛₗ] at *
  simp only [fun i => (h i).1, fun i => (h i).2, smul_zero, Finset.sum_const_zero, and_self]

end RelativeJet
end NonlinearBKNMorphism.Subfibrations
