import NonlinearBKNMorphism.Analysis.ChernLu.VolumeDerivative

/-!
# The divergence of the weighted inverse and the Lee form

At a point write d for the volume-weighted inverse bivector and w for
the matrix of the Hermitian form. The inverse convention is d w = −r Id,
where r is the positive density. The tensor dw below denotes all first
partial derivatives, not the exterior derivative. We antisymmetrize it
explicitly. The calculation applies in arbitrary real coordinates.
-/
noncomputable section
namespace NonlinearBKNMorphism.ChernLu

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local coefficient of Λdω, including both orientations of each plane. -/
def lee (r : ℝ) (d : ι → ι → ℝ) (dw : ι → ι → ι → ℝ) (b : ι) : ℝ :=
  (∑ i, ∑ j, d i j * (dw i j b - dw j i b + dw b i j)) / (2*r)

/-- The coordinate formula ∂ᵢ(r Πⁱʲ) = r Πⁱʲ (Λdω)ᵢ.
The volume derivative uses the logarithmic derivative of the Pfaffian. -/
theorem divergence_lee {r : ℝ} (hr : 0 < r) (d w : ι → ι → ℝ)
    (dd dw : ι → ι → ι → ℝ) (dr : ι → ℝ)
    (hd : ∀ i j, d i j = -d j i) (hw : ∀ i j, w i j = -w j i)
    (hinv : ∀ i k, ∑ j, d i j * w j k = if i = k then -r else 0)
    (hdiff : ∀ i k, ∑ j, (dd i i j * w j k + d i j * dw i j k) =
      if i = k then -dr i else 0)
    (hvol : ∀ k, 2 * dr k = ∑ i, ∑ j, d i j * dw k i j) (b : ι) :
    ∑ i, dd i i b = ∑ k, lee r d dw k * d k b := by
  have flipped (k : ι) :
      ∑ i, ∑ j, d i j * dw j i k = -(∑ i, ∑ j, d i j * dw i j k) := by
    rw [sum_comm, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [hd j i, neg_mul]
  have product (k : ι) :
      ∑ j, (∑ i, dd i i j) * w j k = -r * lee r d dw k := by
    simp only [sum_mul]
    rw [sum_comm]
    have hz := sum_congr (s₁ := univ) rfl (fun i _ => hdiff i k)
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at hz
    unfold lee
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, flipped k, ← hvol k]
    field_simp
    linarith
  have inv' (j : ι) : ∑ k, w j k * d k b = if b = j then -r else 0 := by
    rw [← hinv b j]
    apply sum_congr rfl
    intro k _
    rw [hw j k, hd k b, neg_mul_neg, mul_comm]
  have hh := sum_congr (s₁ := univ) rfl (fun k _ => congrArg (· * d k b) (product k))
  let z (j : ι) := ∑ i, dd i i j
  change (∑ k, (∑ j, z j * w j k) * d k b) = _ at hh
  simp only [sum_mul, mul_assoc] at hh
  rw [sum_comm] at hh
  simp only [← mul_sum, inv', mul_ite_zero, sum_ite_eq, mem_univ, ite_true] at hh
  apply mul_left_cancel₀ (neg_ne_zero.mpr hr.ne')
  rw [mul_comm]
  exact hh

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

/-- Differentiate a coefficient of the inverse identity. -/
private theorem inverse_diff (r : E → ℝ) (D W : ι → ι → E → ℝ)
    (hr : DifferentiableAt ℝ r x)
    (hd : ∀ i j, DifferentiableAt ℝ (D i j) x) (hw : ∀ i j, DifferentiableAt ℝ (W i j) x)
    (he : ∀ᶠ y in 𝓝 x, ∀ i k, ∑ j, D i j y * W j k y = if i = k then -r y else 0)
    (i k : ι) (v : E) :
    ∑ j, (fderiv ℝ (D i j) x v * W j k x + D i j x * fderiv ℝ (W j k) x v) =
      if i = k then -fderiv ℝ r x v else 0 := by
  have h := HasFDerivAt.fun_sum (u := univ) fun j _ =>
    (hd i j).hasFDerivAt.mul (hw j k).hasFDerivAt
  by_cases hk : i = k
  · have e : (fun y => ∑ j, D i j y * W j k y) =ᶠ[𝓝 x] fun y => -r y :=
      he.mono fun y hy => by simpa [hk] using hy i k
    have q := congrArg (fun l : E →L[ℝ] ℝ => l v) (h.unique (hr.hasFDerivAt.neg.congr_of_eventuallyEq e))
    simpa [hk, add_comm, mul_comm] using q
  · have e : (fun y => ∑ j, D i j y * W j k y) =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
      he.mono fun y hy => by simpa [hk] using hy i k
    have q := congrArg (fun l : E →L[ℝ] ℝ => l v)
      (h.unique ((hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq e))
    simpa [hk, add_comm, mul_comm] using q

/-- Coordinate data of the Hermitian volume. The density is specified by
its determinant in the volume chart, independently of any connection. -/
structure InverseFormAt (b : ι → E) (r : E → ℝ) (D W : ι → ι → E → ℝ) (x : E) : Prop where
  pos : 0 < r x
  smooth : DifferentiableAt ℝ r x
  smoothD : ∀ i j, DifferentiableAt ℝ (D i j) x
  smoothW : ∀ i j, DifferentiableAt ℝ (W i j) x
  altD : ∀ i j, D i j x = -D j i x
  altW : ∀ i j, W i j x = -W j i x
  inv : ∀ᶠ y in 𝓝 x, ∀ i k, ∑ j, D i j y * W j k y = if i = k then -r y else 0
  density : ∃ c : ℝ, ∀ᶠ y in 𝓝 x,
    (Matrix.of fun i j => W i j y).det = c * r y ^ 2

def leeCoeff (b : ι → E) (r : E → ℝ) (D W : ι → ι → E → ℝ) (x : E) (k : ι) : ℝ :=
  lee (r x) (fun i j => D i j x) (fun l i j => fderiv ℝ (W i j) x (b l)) k

theorem InverseFormAt.divergence {b : ι → E} {r : E → ℝ} {D W : ι → ι → E → ℝ}
    (h : InverseFormAt b r D W x) (l : ι) :
    ∑ i, fderiv ℝ (D i l) x (b i) = ∑ k, leeCoeff b r D W x k * D k l x :=
  divergence_lee h.pos (fun i j => D i j x) (fun i j => W i j x)
    (fun k i j => fderiv ℝ (D i j) x (b k))
    (fun k i j => fderiv ℝ (W i j) x (b k)) (fun k => fderiv ℝ r x (b k))
    h.altD h.altW h.inv.self_of_nhds
    (fun i k => inverse_diff r D W h.smooth h.smoothD h.smoothW h.inv i k (b i))
    (fun k => volume_derivative h.pos h.smooth h.smoothW h.altD h.inv.self_of_nhds h.density (b k)) l

end NonlinearBKNMorphism.ChernLu

