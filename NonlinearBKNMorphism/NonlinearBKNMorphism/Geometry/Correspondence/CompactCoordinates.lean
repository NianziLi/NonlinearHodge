import NonlinearBKNMorphism.Geometry.FlatBundles.AdmissibleFlatMorphism
import NonlinearBKNMorphism.Geometry.FlatBundles.AffineProjectionIntersection
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Polynomial conjugates on compact subgroups in affine matrix coordinates

An invariant positive Hermitian matrix is obtained by averaging the Gram
matrices of the inverse representation with left Haar measure.  It expresses
the conjugate transpose as a fixed linear function of the inverse matrix.
-/

noncomputable section
namespace NonlinearBKNMorphism.CompactCoefficients

open MeasureTheory Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates

variable {C : Type} [TopologicalSpace C] [Group C] [IsTopologicalGroup C]
  [CompactSpace C] {n : Type} [Fintype n] [DecidableEq n]

private theorem compact_integrable {K E : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] {f : K → E} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [IsTopologicalGroup C] in
private theorem average_posDef [MeasurableSpace C] [BorelSpace C]
    (μ : Measure C) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (A : C → Matrix n n ℂ) (ha : Continuous A) (hp : ∀ k, (A k).PosDef) :
    (∫ k, A k ∂μ).PosDef := by
  have hi := compact_integrable (μ := μ) ha
  let T : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := fun M => Mᴴ
      map_add' := fun _ _ => conjTranspose_add _ _
      map_smul' := by intros; simp }
  have hs : (∫ k, A k ∂μ).IsHermitian := by
    change T.toContinuousLinearMap (∫ k, A k ∂μ) = _
    erw [← T.toContinuousLinearMap.integral_comp_comm hi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun k => (hp k).isHermitian.eq)
  refine PosDef.of_dotProduct_mulVec_pos hs fun x hx => ?_
  let Q : Matrix n n ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => star x ⬝ᵥ (M *ᵥ x)
      map_add' := by intros; rw [add_mulVec,dotProduct_add]
      map_smul' := by intros; rw [smul_mulVec,dotProduct_smul]; rfl }
  let R := Complex.reCLM.comp Q.toContinuousLinearMap
  have hq (k : C) : 0 < R (A k) := (Complex.pos_iff.mp ((hp k).dotProduct_mulVec_pos hx)).1
  refine Complex.pos_iff.mpr ⟨?_,(hs.im_star_dotProduct_mulVec_self x).symm⟩
  change 0 < R (∫ k, A k ∂μ)
  erw [← R.integral_comp_comm hi]
  exact integral_pos_of_integrable_nonneg_ne_zero (R.continuous.comp ha)
    (R.integrable_comp hi) (fun k => (hq k).le) (hq 1).ne'

/-- Unitarization of a continuous matrix representation of a compact group. -/
theorem invariant_gram (ρ : C →* Matrix n n ℂ) (h : Continuous ρ) :
    ∃ H : Matrix n n ℂ, H.PosDef ∧ ∀ k : C, (ρ k)ᴴ * H * ρ k = H := by
  let := borel C
  let : BorelSpace C := ⟨rfl⟩
  let μ : Measure C := Measure.haar
  let A (k : C) := (ρ k⁻¹)ᴴ * ρ k⁻¹
  have ha : Continuous A := (h.comp continuous_inv).matrix_conjTranspose.mul (h.comp continuous_inv)
  have hp (k : C) : (A k).PosDef :=
    PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.mpr ((Group.isUnit k⁻¹).map ρ))
  refine ⟨_,average_posDef μ A ha hp,?_⟩
  intro k
  have hi := compact_integrable (μ := μ) ha
  rw [← integral_const_mul_of_integrable hi,
    ← integral_mul_const_of_integrable (hi.const_mul (ρ k)ᴴ)]
  have he (x : C) : (ρ k)ᴴ * A x * ρ k = A (k⁻¹ * x) := by
    simp [A,mul_assoc]
  simp_rw [he]
  exact integral_mul_left_eq_self A k⁻¹

/-- The conjugate transpose is an explicit linear function of inverse
matrix entries, for either branch of the affine coordinates. -/
theorem conjugate_transpose_formula (ρ : C →* Matrix n n ℂ) (h : Continuous ρ) :
    ∃ H : Matrix n n ℂ, H.PosDef ∧ ∀ k : C, (ρ k)ᴴ = H * ρ k⁻¹ * H⁻¹ := by
  obtain ⟨H,hp,he⟩ := invariant_gram ρ h
  refine ⟨H,hp,fun k => ?_⟩
  have hmul : ρ k * ρ k⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have hi : H * H⁻¹ = 1 := H.mul_nonsing_inv (H.isUnit_iff_isUnit_det.mp hp.isUnit)
  calc
    (ρ k)ᴴ = (ρ k)ᴴ * H * ρ k * ρ k⁻¹ * H⁻¹ := by
      rw [mul_assoc ((ρ k)ᴴ * H),hmul,mul_one,mul_assoc,hi,mul_one]
    _ = H * ρ k⁻¹ * H⁻¹ := by rw [he]

omit [TopologicalSpace C] [Group C] [IsTopologicalGroup C] [CompactSpace C] in
private theorem star_entry {ι : Type} (a : C → ι → ℂ) (M N : C → Matrix n n ℂ)
    (H : Matrix n n ℂ) (he : ∀ k, (M k)ᴴ = H * N k * H⁻¹)
    (hp : ∀ i j, IsPoly a (fun k => N k i j)) (i j : n) :
    IsPoly a (fun k => star (M k i j)) := by
  change IsPoly a (fun k => (M k)ᴴ j i)
  simp_rw [he,Matrix.mul_apply]
  exact poly_sum _ fun r => (poly_sum _ fun s =>
    (poly_const a (H j s)).mul (hp s r)).mul (poly_const a (H⁻¹ r i))

variable (G : ReductiveGroup)

private def matRep (φ : C →* G.Points) : C →* Matrix (Fin G.n) (Fin G.n) ℂ where
  toFun k := LinearMap.toMatrix' (φ k).val.val
  map_one' := by rw [map_one]; exact LinearMap.toMatrix'_one
  map_mul' k l := by rw [map_mul]; exact LinearMap.toMatrix'_mul _ _

omit [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C] in
private theorem matRep_eq (φ : C →* G.Points) (k : C) (i j : Fin G.n) :
    matRep G φ k i j = G.coord (φ k) (true,i,j) := by
  change LinearMap.toMatrix' (φ k).val.val i j = _
  have hs : (Pi.single j 1 : Fin G.n → ℂ) = (fun k : Fin G.n => if k = j then 1 else 0) := by
    funext k
    simp [Pi.single_apply]
  simp [LinearMap.toMatrix'_apply,ReductiveGroup.coord,entries,hs]

omit [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C] in
private theorem matRep_inv_eq (φ : C →* G.Points) (k : C) (i j : Fin G.n) :
    matRep G φ k⁻¹ i j = G.coord (φ k) (false,i,j) := by
  rw [matRep_eq,map_inv]
  rfl

/-- Complex conjugation of each affine matrix coordinate is polynomial
on the compact subgroup, including the coordinates of the inverse. -/
theorem coord_star (φ : C →* G.Points) (h : Continuous (G.coord ∘ φ))
    (i : Slot G.n) : IsPoly (G.coord ∘ φ) (fun k => star (G.coord (φ k) i)) := by
  have hm : Continuous (matRep G φ) := by
    apply continuous_matrix
    intro i j
    simp_rw [matRep_eq]
    exact (continuous_apply (true,i,j)).comp h
  obtain ⟨H,_,he⟩ := conjugate_transpose_formula (matRep G φ) hm
  rcases i with ⟨_|_,i,j⟩
  · simp_rw [← matRep_inv_eq]
    refine star_entry _ (fun k => matRep G φ k⁻¹) (matRep G φ) H ?_ ?_ i j
    · intro k
      simpa only [inv_inv] using he k⁻¹
    · intro a b
      simp_rw [matRep_eq]
      exact poly_var (G.coord ∘ φ) (true,a,b)
  · simp_rw [← matRep_eq]
    refine star_entry _ (matRep G φ) (fun k => matRep G φ k⁻¹) H he ?_ i j
    intro a b
    simp_rw [matRep_inv_eq]
    exact poly_var (G.coord ∘ φ) (false,a,b)

section Algebraic

omit [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]

/-- Simultaneous polynomiality of multiplication and of the inverse
coordinates of a product, pulled back along any group homomorphism. -/
theorem coord_mul (φ : C →* G.Points) :
    PolyMap (pairCoords (G.coord ∘ φ) (G.coord ∘ φ)) (G.coord ∘ φ)
      (fun p : C × C => p.1 * p.2) := by
  let a := pairCoords (G.coord ∘ φ) (G.coord ∘ φ)
  rintro ⟨_|_,i,j⟩
  · change IsPoly a (fun p => G.coord (φ (p.1 * p.2)) (false,i,j))
    simp_rw [← matRep_inv_eq,_root_.mul_inv_rev,map_mul,Matrix.mul_apply,matRep_inv_eq]
    exact poly_sum _ fun r => (poly_var a (.inr (false,i,r))).mul (poly_var a (.inl (false,r,j)))
  · change IsPoly a (fun p => G.coord (φ (p.1 * p.2)) (true,i,j))
    simp_rw [← matRep_eq,map_mul,Matrix.mul_apply,matRep_eq]
    exact poly_sum _ fun r => (poly_var a (.inl (true,i,r))).mul (poly_var a (.inr (true,r,j)))

theorem coord_mul_self :
    PolyMap (pairCoords G.coord G.coord) G.coord
      (fun p : G.Points × G.Points => p.1 * p.2) :=
  coord_mul G (MonoidHom.id G.Points)

theorem coord_injective : Function.Injective G.coord := by
  intro k l h
  apply Subtype.ext
  apply Units.ext
  apply LinearMap.toMatrix'.injective
  ext i j
  have e := congrFun h (true,i,j)
  change G.coord (MonoidHom.id G.Points k) (true,i,j) =
    G.coord (MonoidHom.id G.Points l) (true,i,j) at e
  rw [← matRep_eq G (MonoidHom.id G.Points) k i j,
      ← matRep_eq G (MonoidHom.id G.Points) l i j] at e
  exact e

end Algebraic

end NonlinearBKNMorphism.CompactCoefficients
