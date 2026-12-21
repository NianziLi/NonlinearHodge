import NonlinearBKNMorphism.Geometry.FlatBundles.AffineProjectionIntersection
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Matrix coefficients on a compact group

Assume that a family of continuous coordinates separates points, that
multiplication is polynomial in the two sets of coordinates, and that the
conjugates of the coordinates are polynomial. Every continuous finite
dimensional complex matrix representation then has polynomial entries.

For a fixed column, the rows yielding polynomial matrix coefficients form
a closed subspace of a finite dimensional space. Haar averages of the
inverse representation with polynomial weights belong to this subspace
by left invariance. Stone–Weierstrass gives the same result for continuous
weights. Taking the entries of the original representation as weights
recovers the rows of the identity matrix.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates

namespace NonlinearBKNMorphism.CompactCoefficients

variable {K I n : Type} {a : K → I → ℂ}

/-- Closure of the coordinate algebra under conjugation follows from
closure on the generators. -/
theorem polynomial_star (hstar : ∀ i, IsPoly a (fun k => star (a k i)))
    {f : K → ℂ} (hf : IsPoly a f) : IsPoly a (fun k => star (f k)) := by
  obtain ⟨p,hp⟩ := hf
  rw [← funext hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact poly_const a _
  | add p q h₁ h₂ => simp only [map_add,star_add]; exact h₁.add h₂
  | mul_X p i h => simp only [map_mul,MvPolynomial.eval_X,star_mul]; exact (hstar i).mul h

variable [TopologicalSpace K]

private def polynomialAlgebra (a : K → I → ℂ)
    (hstar : ∀ i, IsPoly a (fun k => star (a k i))) : StarSubalgebra ℂ C(K, ℂ) where
  carrier := {f | IsPoly a f}
  zero_mem' := poly_const a 0
  one_mem' := poly_const a 1
  add_mem' := fun hp hq => IsPoly.add hp hq
  mul_mem' := fun hp hq => IsPoly.mul hp hq
  algebraMap_mem' := fun c => poly_const a c
  star_mem' := polynomial_star hstar

variable [CompactSpace K]

/-- Complex Stone–Weierstrass for the chosen coordinate polynomials. -/
theorem polynomial_dense (ha : Continuous a) (hinj : Function.Injective a)
    (hstar : ∀ i, IsPoly a (fun k => star (a k i))) :
    Dense {f : C(K, ℂ) | IsPoly a f} := by
  let A := polynomialAlgebra a hstar
  have sep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ : ∃ i, a x i ≠ a y i := by
      by_contra! h
      exact hxy (hinj (funext h))
    let f : C(K, ℂ) := ⟨fun k => a k i, (continuous_apply i).comp ha⟩
    have hf : f ∈ A := poly_var a i
    exact ⟨_,⟨f,hf,rfl⟩,hi⟩
  intro f
  change f ∈ closure (A : Set C(K, ℂ))
  rw [← StarSubalgebra.topologicalClosure_coe,
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A sep]
  exact StarSubalgebra.mem_top

section Averages

variable [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]

private theorem integrable_of_continuous {f : K → ℂ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private theorem eval_pair_continuous (ha : Continuous a) (g : K)
    (p : MvPolynomial (I ⊕ I) ℂ) :
    Continuous (fun h => MvPolynomial.eval (pairCoords a a (g,h)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    apply hp.mul
    cases i with
    | inl i => exact (show Continuous (fun _ : K => a g i) from continuous_const)
    | inr i => exact (continuous_apply i).comp ha

/-- Integration in the second variable of a polynomial in both sets
of coordinates preserves polynomiality in the first variable. -/
theorem polynomial_integral (ha : Continuous a) {p : K × K → ℂ}
    (hp : IsPoly (pairCoords a a) p) (q : K → ℂ) (hq : Continuous q) :
    IsPoly a (fun g => ∫ h, p (g,h) * q h ∂μ) := by
  obtain ⟨P,hP⟩ := hp
  rw [← funext hP]
  clear hP
  induction P using MvPolynomial.induction_on generalizing q with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact poly_const a _
  | add P Q h₁ h₂ =>
    have h (g : K) (R : MvPolynomial (I ⊕ I) ℂ) :=
      integrable_of_continuous μ ((eval_pair_continuous ha g R).mul hq)
    simp only [map_add,add_mul]
    convert (h₁ q hq).add (h₂ q hq) using 1
    funext g
    exact integral_add (h g P) (h g Q)
  | mul_X P i h =>
    simp only [map_mul,MvPolynomial.eval_X]
    cases i with
    | inl i =>
      simp only [pairCoords,Sum.elim_inl,mul_right_comm _ (a _ i),integral_mul_const]
      exact (h q hq).mul (poly_var a i)
    | inr i =>
      simp only [pairCoords,Sum.elim_inr,mul_assoc]
      exact h (fun x => a x i * q x) (((continuous_apply i).comp ha).mul hq)

/-- A continuous weighted integral for the uniform topology on maps
from a compact space. -/
private theorem continuous_weighted (q : K → ℂ) (hq : Continuous q) :
    Continuous (fun p : C(K, ℂ) => ∫ h, p h * q h ∂μ) := by
  let f : C(K, ℂ) := ⟨q,hq⟩
  let L : C(K, ℂ) →L[ℂ] (K →₁[μ] ℂ) := ContinuousMap.toLp 1 μ ℂ
  have h := (continuous_integral (μ := μ) (G := ℂ)).comp
    (L.continuous.comp (continuous_id.mul (continuous_const (y := f))))
  apply h.congr
  intro p
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ (p * f))

end Averages

variable [Group K] [IsTopologicalGroup K] [Fintype n] [DecidableEq n]

/-- Rows giving polynomial entries in the specified column. -/
private def rows (a : K → I → ℂ) (ρ : K →* Matrix n n ℂ) (j : n) :
    Submodule ℂ (n → ℂ) where
  carrier := {v | IsPoly a (fun g => ∑ k, v k * ρ g k j)}
  zero_mem' := by
    change IsPoly a (fun g => ∑ k, (0 : n → ℂ) k * ρ g k j)
    simpa using poly_const a 0
  add_mem' := by
    intro v w hv hw
    change IsPoly a (fun g => ∑ k, (v + w) k * ρ g k j)
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    exact IsPoly.add hv hw
  smul_mem' := by
    intro c v hv
    change IsPoly a (fun g => ∑ k, (c • v) k * ρ g k j)
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    exact (poly_const a c).mul hv

section Invariant

variable [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [IsFiniteMeasure μ] [IsMulLeftInvariant μ]
    (ρ : K →* Matrix n n ℂ) (hρ : Continuous ρ)

private def weightedRow (i : n) (p : C(K, ℂ)) (k : n) : ℂ :=
  ∫ h, p h * ρ h⁻¹ i k ∂μ

include hρ in
private theorem weightedRow_mul (p : C(K, ℂ)) (i j : n) (g : K) :
    ∑ k, weightedRow μ ρ i p k * ρ g k j =
      ∫ h, p (g * h) * ρ h⁻¹ i j ∂μ := by
  have hint (k : n) : Integrable (fun h => (p h * ρ h⁻¹ i k) * ρ g k j) μ :=
    integrable_of_continuous μ
      ((p.continuous.mul ((hρ.comp continuous_inv).matrix_elem i k)).mul continuous_const)
  calc
    _ = ∫ h, ∑ k, (p h * ρ h⁻¹ i k) * ρ g k j ∂μ := by
      rw [integral_finsetSum _ (fun k _ => hint k)]
      simp only [weightedRow,integral_mul_const]
    _ = ∫ h, p h * ρ (h⁻¹ * g) i j ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun h => by
        simp only [map_mul,Matrix.mul_apply,Finset.mul_sum,mul_assoc]
    _ = _ := by
      rw [← integral_mul_left_eq_self (μ := μ) (fun h => p h * ρ (h⁻¹ * g) i j) g]
      simp only [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]

include hρ in
private theorem weightedRow_mem (ha : Continuous a) (hinj : Function.Injective a)
    (hmul : PolyMap (pairCoords a a) a (fun z => z.1 * z.2))
    (hstar : ∀ i, IsPoly a (fun k => star (a k i))) (i j : n) (p : C(K, ℂ)) :
    weightedRow μ ρ i p ∈ rows a ρ j := by
  have hc : Continuous (weightedRow μ ρ i) :=
    continuous_pi fun k => continuous_weighted μ _ ((hρ.comp continuous_inv).matrix_elem i k)
  have hclosed := (rows a ρ j).isClosed_of_finiteDimensional.preimage hc
  apply closure_minimal _ hclosed (polynomial_dense ha hinj hstar p)
  intro q hq
  change IsPoly a (fun g => ∑ k, weightedRow μ ρ i q k * ρ g k j)
  simp_rw [weightedRow_mul μ ρ hρ q i j]
  exact polynomial_integral μ ha (IsPoly.comp hq hmul) _
    ((hρ.comp continuous_inv).matrix_elem i j)

omit [IsMulLeftInvariant μ] in
include hρ in
private theorem sum_weightedRow [IsProbabilityMeasure μ] (i : n) :
    ∑ l, weightedRow μ ρ l ⟨fun h => ρ h i l,hρ.matrix_elem i l⟩ =
      (1 : Matrix n n ℂ) i := by
  funext k
  have hint (l : n) : Integrable (fun h => ρ h i l * ρ h⁻¹ l k) μ :=
    integrable_of_continuous μ ((hρ.matrix_elem i l).mul
      ((hρ.comp continuous_inv).matrix_elem l k))
  rw [Finset.sum_apply]
  change (∑ l, ∫ h, ρ h i l * ρ h⁻¹ l k ∂μ) = _
  rw [← integral_finsetSum _ (fun l _ => hint l)]
  simp_rw [← Matrix.mul_apply,← map_mul,mul_inv_cancel,map_one]
  simp

end Invariant

/-- Continuous representations of a compact group have polynomial matrix
coefficients in any separating, conjugation-stable system of continuous
coordinates with polynomial multiplication. No polynomiality assumption on
the inverse map is needed. -/
theorem matrix_coefficients (a : K → I → ℂ) (ha : Continuous a)
    (hinj : Function.Injective a)
    (hmul : PolyMap (pairCoords a a) a (fun z => z.1 * z.2))
    (hstar : ∀ i, IsPoly a (fun k => star (a k i)))
    (ρ : K →* Matrix n n ℂ) (hρ : Continuous ρ) (i j : n) :
    IsPoly a (fun g => ρ g i j) := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ := haarMeasure (⊤ : PositiveCompacts K)
  let : IsProbabilityMeasure μ :=
    ⟨by simpa only [PositiveCompacts.coe_top] using
      (haarMeasure_self (K₀ := (⊤ : PositiveCompacts K)))⟩
  have h : (1 : Matrix n n ℂ) i ∈ rows a ρ j := by
    rw [← sum_weightedRow μ ρ hρ i]
    exact Submodule.sum_mem _ fun l _ => weightedRow_mem μ ρ hρ ha hinj hmul hstar l j _
  change IsPoly a (fun g => ∑ k, (1 : Matrix n n ℂ) i k * ρ g k j) at h
  simpa only [← Matrix.mul_apply,one_mul] using h

/-- Basis-independent version for a continuous representation, with
continuity expressed by its orbit maps. -/
theorem coefficient (a : K → I → ℂ) (ha : Continuous a)
    (hinj : Function.Injective a)
    (hmul : PolyMap (pairCoords a a) a (fun z => z.1 * z.2))
    (hstar : ∀ i, IsPoly a (fun k => star (a k i)))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : K →* Module.End ℂ V) (hρ : ∀ v, Continuous (fun g => ρ g v))
    (ℓ : V →ₗ[ℂ] ℂ) (v : V) : IsPoly a (fun g => ℓ (ρ g v)) := by
  let d := Module.finrank ℂ V
  let b := Module.finBasis ℂ V
  let R : K →* Matrix (Fin d) (Fin d) ℂ :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.toRingHom.toMonoidHom.comp ρ
  have he (i j : Fin d) (g : K) : R g i j = b.repr (ρ g (b j)) i :=
    LinearMap.toMatrixAlgEquiv_apply b (ρ g) i j
  have hr : Continuous R := by
    apply continuous_matrix
    intro i j
    simp_rw [he]
    exact (b.coord i).continuous_of_finiteDimensional.comp (hρ (b j))
  have hp (i j : Fin d) : IsPoly a (fun g => b.repr (ρ g (b j)) i) := by
    simp_rw [← he]
    exact matrix_coefficients a ha hinj hmul hstar R hr i j
  have hj (j : Fin d) : IsPoly a (fun g => ℓ (ρ g (b j))) := by
    convert poly_sum (fun i g => b.repr (ρ g (b j)) i * ℓ (b i))
      (fun i => (hp i j).mul (poly_const a _)) using 1
    funext g
    have h := congrArg ℓ (b.sum_repr (ρ g (b j)))
    simpa only [_root_.map_sum,map_smul,smul_eq_mul] using h.symm
  convert poly_sum (fun j g => b.repr v j * ℓ (ρ g (b j)))
    (fun j => (poly_const a _).mul (hj j)) using 1
  funext g
  have h := congrArg (fun w => ℓ (ρ g w)) (b.sum_repr v)
  simpa only [_root_.map_sum,map_smul,smul_eq_mul] using h.symm

end NonlinearBKNMorphism.CompactCoefficients
