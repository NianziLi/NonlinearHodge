import NonlinearBKNMorphism.Analysis.Bochner.MetricVolume
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianDirection

/-!
# Divergence of the volume-weighted Kähler bivector

A closed nondegenerate skew matrix of class C¹ determines a density
and a bivector in each chart. Differentiation of the determinant and
of the inverse gives the vanishing of the divergence of their product.
This is the local identity needed in the balanced Stokes formula.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Bundle Filter Matrix Set MeasureTheory TopologicalSpace
open scoped Manifold Topology ContDiff

universe u v w z

namespace KahlerMatrix

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private def detMap : ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := show Continuous (fun m : ι → ι → ℝ => (Matrix.of m).det) from
    (show Continuous (fun m : ι → ι → ℝ => Matrix.of m) from continuous_id).matrix_det

variable {x : E} {A : E → Matrix ι ι ℝ}
    (ha : ∀ i j, ContDiffAt ℝ 1 (fun y => A y i j) x) (hn : (A x).det ≠ 0)

private theorem smooth_det (h : ∀ i j, ContDiffAt ℝ 1 (fun y => A y i j) x) :
    ContDiffAt ℝ 1 (fun y => (A y).det) x :=
  (detMap (ι := ι)).contDiffAt.comp x
    (show ContDiffAt ℝ 1 (fun y i j => A y i j) x from
      contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (h i))

include ha hn in
private theorem smooth_inv (i j : ι) : ContDiffAt ℝ 1 (fun y => (A y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((smooth_det ha).inv hn).mul
  apply smooth_det
  intro k l
  by_cases h : k = j
  · simp only [Matrix.updateRow_apply, h, ite_true]
    exact contDiffAt_const
  · simp [Matrix.updateRow_apply, h]
    exact ha k l

private theorem det_replace {M : Matrix ι ι ℝ} (h : M.det ≠ 0) (i : ι) (v : ι → ℝ) :
    (M.updateRow i v).det = (∑ j, v j * M⁻¹ j i) * M.det := by
  have he : ∑ k, (v ᵥ* M⁻¹) k • M k = v := by
    have hv : v ᵥ* M⁻¹ ᵥ* M = v := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr h),
        Matrix.vecMul_one]
    ext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul_apply,
      dotProduct, Matrix.col_apply] using congrFun hv j
  exact (congrArg (fun z => (M.updateRow i z).det) he.symm).trans
    (Matrix.det_updateRow_sum M i (v ᵥ* M⁻¹))

include ha hn in
/-- Jacobi's determinant formula in a prescribed direction. -/
theorem det_derivative (v : E) :
    fderiv ℝ (fun y => (A y).det) x v =
      (∑ i, ∑ j, (A x)⁻¹ j i * fderiv ℝ (fun y => A y i j) x v) * (A x).det := by
  let R (y : E) (i j : ι) := A y i j
  have h (i j : ι) : DifferentiableAt ℝ (fun y => A y i j) x :=
    (ha i j).differentiableAt (by simp)
  have hR (i : ι) : DifferentiableAt ℝ (fun y => R y i) x := differentiableAt_pi.mpr (h i)
  have hd : DifferentiableAt ℝ R x := differentiableAt_pi.mpr hR
  change fderiv ℝ (detMap ∘ R) x v = _
  rw [((detMap.hasFDerivAt (R x)).comp x hd.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((A x).updateRow i (fderiv ℝ R x v i)).det = _
  rw [det_replace hn]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h₁ := fderiv_apply hd i
  have h₂ := fderiv_apply (hR i) j
  change _ = _ * fderiv ℝ (fun y => R y i j) x v
  rw [h₂, h₁, mul_comm]
  rfl

include ha hn in
theorem inv_derivative (v : E) (i l : ι) :
    fderiv ℝ (fun y => (A y)⁻¹ i l) x v =
      -∑ b, (∑ a, (A x)⁻¹ i a * fderiv ℝ (fun y => A y a b) x v) * (A x)⁻¹ b l := by
  let dA := Matrix.of fun a b => fderiv ℝ (fun y => A y a b) x v
  let dC := Matrix.of fun a b => fderiv ℝ (fun y => (A y)⁻¹ a b) x v
  have hA (a b) := (ha a b).differentiableAt (by simp)
  have hC (a b) := (smooth_inv ha hn a b).differentiableAt (by simp)
  have he : (A x)⁻¹ * dA + dC * A x = 0 := by
    ext r j
    have hg : (fun y => ∑ k, (A y)⁻¹ r k * A y k j) =ᶠ[𝓝 x]
        (fun _ => (1 : Matrix ι ι ℝ) r j) := by
      filter_upwards [(smooth_det ha).continuousAt.eventually_ne hn] with y hy
      exact congrArg (fun m : Matrix ι ι ℝ => m r j)
        (Matrix.nonsing_inv_mul (A y) (isUnit_iff_ne_zero.mpr hy))
    have h := congrArg (fun p : E →L[ℝ] ℝ => p v) (hg.fderiv_eq (𝕜 := ℝ))
    rw [fderiv_fun_sum (A := fun k y => (A y)⁻¹ r k * A y k j) (fun k _ => (hC r k).mul (hA k j)), fderiv_fun_const] at h
    simp only [fderiv_fun_mul (hC _ _) (hA _ _), sum_apply,
      add_apply, smul_apply, smul_eq_mul,
      Pi.zero_apply, zero_apply] at h
    simp only [Matrix.add_apply, Matrix.mul_apply, dA, dC, Matrix.of_apply,
      Matrix.zero_apply, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl (fun k _ => congrArg (_ + ·) (mul_comm _ _))).trans h
  have h := congrArg (fun m : Matrix ι ι ℝ => m * (A x)⁻¹) he
  simp only [add_mul, Matrix.mul_assoc dC, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),
    Matrix.mul_one, zero_mul] at h
  exact congrArg (fun m : Matrix ι ι ℝ => m i l) (eq_neg_of_add_eq_zero_right h)

def root (A : E → Matrix ι ι ℝ) (x : E) : ℝ := Real.sqrt |(A x).det|

include ha hn in
private theorem smooth_root : ContDiffAt ℝ 1 (root A) x :=
  ((smooth_det ha).abs hn).sqrt (abs_pos.mpr hn).ne'

include ha hn in
theorem root_derivative (v : E) :
    2 * fderiv ℝ (root A) x v =
      (∑ i, ∑ j, (A x)⁻¹ j i * fderiv ℝ (fun y => A y i j) x v) * root A x := by
  have h := (smooth_det ha).differentiableAt (by simp)
  have hp := abs_pos.mpr hn
  have hs : (SignType.sign (A x).det : ℝ) * (A x).det = |(A x).det| := by
    rcases lt_or_gt_of_ne hn with h₀ | h₀
    · simp [abs_of_neg h₀]
    · simp [abs_of_pos h₀]
  unfold root
  rw [fderiv_sqrt (h.abs hn) hp.ne', (h.hasFDerivAt.abs hn).fderiv,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    det_derivative ha hn]
  have hne := (Real.sqrt_pos.mpr hp).ne'
  generalize (∑ i, ∑ j, (A x)⁻¹ j i * fderiv ℝ (fun y => A y i j) x v) = t
  field_simp
  nlinarith only [congrArg (t * ·) (hs.trans (Real.sq_sqrt hp.le).symm)]

omit [DecidableEq ι] in
private theorem closed_trace (C : Matrix ι ι ℝ) (d : ι → ι → ι → ℝ)
    (hs : ∀ i j, C i j = -C j i) (hd : ∀ i a b, d i a b - d a i b = d b a i) (b : ι) :
    2 * (∑ i, ∑ a, C i a * d i a b) = ∑ i, ∑ a, C a i * d b i a := by
  rw [Finset.sum_comm (f := fun i a => C a i * d b i a)]
  have h : (∑ i, ∑ a, C i a * d i a b) = ∑ i, ∑ a, -(C i a * d a i b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hs a i, neg_mul]
  rw [two_mul]
  conv_lhs => rhs; rw [h]
  simp only [← Finset.sum_add_distrib, ← sub_eq_add_neg, ← mul_sub, hd]

/-- The product of a constant normalization, the symplectic density and
the inverse skew matrix, in coordinates. -/
def weighted (A : E → Matrix ι ι ℝ) (c : ℝ) (i l : ι) (x : E) : ℝ :=
  c * (root A x * (A x)⁻¹ i l)

include ha hn in
theorem smooth_weighted (c : ℝ) (i l : ι) : ContDiffAt ℝ 1 (weighted A c i l) x :=
  contDiffAt_const.mul ((smooth_root ha hn).mul (smooth_inv ha hn i l))

include ha hn in
/-- The coordinate expression of dΩ = 0 implies every weighted column
of the inverse form is divergence free. -/
theorem divergence_zero (b : ι → E) (c : ℝ)
    (hs : ∀ i j, (A x)⁻¹ i j = -(A x)⁻¹ j i)
    (hd : ∀ i j k, fderiv ℝ (fun y => A y j k) x (b i) -
      fderiv ℝ (fun y => A y i k) x (b j) = fderiv ℝ (fun y => A y j i) x (b k))
    (l : ι) : ∑ i, fderiv ℝ (weighted A c i l) x (b i) = 0 := by
  let d (i a k) := fderiv ℝ (fun y => A y a k) x (b i)
  let C := (A x)⁻¹
  let t (k) := ∑ i, ∑ a, C a i * d k i a
  have h₂ : 2 * (∑ i, fderiv ℝ (fun y => (A y)⁻¹ i l) x (b i)) =
      -∑ k, t k * C k l := by
    simp only [inv_derivative ha hn, Finset.sum_neg_distrib, mul_neg]
    rw [Finset.sum_comm (f := fun i k =>
      (∑ a, C i a * d i a k) * C k l), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, ← mul_assoc]
    exact congrArg (· * C k l) (closed_trace C d hs hd k)
  have hr := (smooth_root ha hn).differentiableAt (by simp)
  have hi (i) := (smooth_inv ha hn i l).differentiableAt (by simp)
  have hh : 2 * (∑ i, fderiv ℝ (fun y => root A y * (A y)⁻¹ i l) x (b i)) = 0 := by
    simp only [fderiv_fun_mul hr (hi _), add_apply, smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [mul_add, mul_left_comm 2, h₂, mul_neg, neg_add_eq_zero]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm 2, root_derivative ha hn]
    change root A x * (t i * C i l) = C i l * (t i * root A x)
    ring
  have hz := (mul_eq_zero.mp hh).resolve_left (two_ne_zero (α := ℝ))
  unfold weighted
  simp only [fderiv_const_mul (hr.fun_mul (hi _)), smul_apply, smul_eq_mul,
    ← Finset.mul_sum, hz, mul_zero]

end KahlerMatrix
namespace MetricTensor

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
  [IsManifold 𝓘(ℝ, B) ∞ S] {n d : ℕ}
  (g : MetricTensor B S) (b : Module.Basis (Fin d) ℝ B)

local notation "E" => 𝓘(ℝ, B)

private def forward (p s : S) : B →ₗ[ℝ] B :=
  ((trivializationAt B (TangentSpace E) p).continuousLinearMapAt ℝ s).toLinearMap

private def back (p s : S) : B →ₗ[ℝ] B :=
  ((trivializationAt B (TangentSpace E) p).symmL ℝ s).toLinearMap

private def minusI : B →ₗ[ℝ] B :=
  ((-Complex.I) • (LinearMap.id : B →ₗ[ℂ] B)).restrictScalars ℝ

private theorem minusI_apply (v : B) : minusI v = -(Complex.I • v) :=
  neg_smul Complex.I v

/-- Covariant skew matrix of -Ω, with the sign chosen so that the inverse
represents the standard bivector e∧Je. -/
def skewMatrix (p : S) (y : B) : Matrix (Fin d) (Fin d) ℝ :=
  let s := (chartAt B p).symm y
  let R := back (B := B) p s
  LinearMap.BilinForm.toMatrix b ((g.form s).comp (minusI.comp R) R)

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
private theorem det_minusI (K : B →ₗ[ℝ] B) (h : ∀ v, K (K v) = -v) :
    |LinearMap.det K| = 1 := by
  have e : K.comp K = (-1 : ℝ) • LinearMap.id := by
    ext v
    simp only [LinearMap.comp_apply, h, LinearMap.neg_apply, LinearMap.id_apply, neg_one_smul]
  have h' := congrArg (fun L : B →ₗ[ℝ] B => |LinearMap.det L|) e
  simp only [LinearMap.det_comp, abs_mul, LinearMap.det_smul, abs_pow, abs_neg, abs_one,
    one_pow, LinearMap.det_id, mul_one] at h'
  nlinarith [abs_nonneg (LinearMap.det K)]

/-- The symplectic density is the Gram density of the Riemannian metric. -/
theorem root_density (p s : S) (hs : s ∈ (chartAt B p).source) :
    (n.factorial : ℝ) * KahlerMatrix.root (g.skewMatrix b p) (chartAt B p s) =
      g.density b n p s := by
  let T := trivializationAt B (TangentSpace E) p
  let L := forward (B := B) p s
  let R := back (B := B) p s
  let K := (L.comp minusI).comp R
  have hr : Function.LeftInverse R L := T.symmL_continuousLinearMapAt (R := ℝ) hs
  have hl : Function.LeftInverse L R := T.continuousLinearMapAt_symmL (R := ℝ) hs
  have hk (v : B) : K (K v) = -v := by
    change L (minusI (R (L (minusI (R v))))) = _
    rw [hr, minusI_apply, minusI_apply, smul_neg, smul_smul, Complex.I_mul_I,
      neg_one_smul, neg_neg, map_neg, hl]
  let G := (g.form s).comp R R
  have he : g.skewMatrix b p (chartAt B p s) =
      LinearMap.BilinForm.toMatrix b (G.comp K LinearMap.id) := by
    simp only [skewMatrix, (chartAt B p).left_inv hs]
    congr 1
    ext v w
    change g.form s (minusI (R v)) (R w) = g.form s (R (L (minusI (R v)))) (R w)
    rw [hr]
  unfold KahlerMatrix.root
  rw [he, LinearMap.BilinForm.toMatrix_comp b b, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, LinearMap.det_toMatrix, LinearMap.det_toMatrix,
    LinearMap.det_id, mul_one, abs_mul, det_minusI K hk, one_mul]
  rfl

variable {fr : S → Module.Basis (Fin n) ℂ B}
  (hu : ∀ s i j, g.form s (realFrame (fr s) i) (realFrame (fr s) j) =
    if i = j then 1 else 0)

include hu in
private theorem inverse_basis (p s : S) (hs : s ∈ (chartAt B p).source) :
    let L := forward (B := B) p s
    g.skewMatrix b p (chartAt B p s) *
      (Matrix.of fun j k => ∑ i, b.coord j (L (realFrame (fr s) i)) *
        b.coord k (L (Complex.I • realFrame (fr s) i))) = 1 := by
  let T := trivializationAt B (TangentSpace E) p
  let L := forward (B := B) p s
  let R := back (B := B) p s
  let J := -minusI (B := B)
  have hJ (v : B) : J v = Complex.I • v := by simp [J,minusI_apply]
  let G := (g.form s).comp minusI LinearMap.id
  have he (v : B) : ∑ i, G v (realFrame (fr s) i) • (Complex.I • realFrame (fr s) i) = v := by
    have h := congrArg J (unitary_expansion _ _ (hu s) (minusI v))
    rw [map_sum, hJ (minusI v)] at h
    simp only [map_smul] at h
    simp only [hJ, minusI_apply, smul_neg, smul_smul, Complex.I_mul_I,
      neg_one_smul, neg_neg] at h
    simpa only [G, LinearMap.BilinForm.comp_apply, LinearMap.id_apply, minusI_apply] using h
  have hM : g.skewMatrix b p (chartAt B p s) = Matrix.of fun i j => G (R (b i)) (R (b j)) := by
    ext i j
    simp only [skewMatrix, (chartAt B p).left_inv hs, LinearMap.BilinForm.toMatrix_apply]
    rfl
  dsimp only
  rw [hM]
  exact inverse_matrix b L R (T.symmL_continuousLinearMapAt (R := ℝ) hs)
    (T.continuousLinearMapAt_symmL (R := ℝ) hs) _ _ G he

include hu in
private theorem inverse_skew (p s : S) (hs : s ∈ (chartAt B p).source) (j k : Fin d) :
    (g.skewMatrix b p (chartAt B p s))⁻¹ j k = -(g.skewMatrix b p (chartAt B p s))⁻¹ k j := by
  rw [Matrix.inv_eq_right_inv (g.inverse_basis b hu p s hs)]
  simp only [Matrix.of_apply, Fintype.sum_sum_type, realFrame, Sum.elim_inl,
    Sum.elim_inr, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, mul_neg,
    Finset.sum_neg_distrib]
  simp only [mul_comm, neg_add_rev, neg_neg]

include hu in
private theorem contraction_bivector (p s : S) (hs : s ∈ (chartAt B p).source)
    (M : B →L[ℝ] B →L[ℝ] ℝ) :
    let L := forward (B := B) p s
    ∑ j, ∑ k, (g.skewMatrix b p (chartAt B p s))⁻¹ j k * M (b j) (b k) =
      ∑ i, (M (L (fr s i)) (L (Complex.I • fr s i)) -
        M (L (Complex.I • fr s i)) (L (fr s i))) := by
  let L := forward (B := B) p s
  let N : B →ₗ[ℝ] B →ₗ[ℝ] ℝ :=
    ContinuousLinearMap.coeLM ℝ |>.comp M.toLinearMap
  have he := expand_pair b LinearMap.id LinearMap.id (fun _ => rfl)
    (fun i => L (realFrame (fr s) i)) (fun i => L (Complex.I • realFrame (fr s) i)) N
  simp only [LinearMap.id_apply] at he
  rw [Matrix.inv_eq_right_inv (g.inverse_basis b hu p s hs)]
  refine he.symm.trans ?_
  simp only [Fintype.sum_sum_type, realFrame, Sum.elim_inl, Sum.elim_inr, smul_smul,
    Complex.I_mul_I, neg_one_smul, map_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg,
    Finset.sum_sub_distrib]
  rfl

/-- The local Kähler hypothesis involves only the covariant form.
The differential identity is ∂ᵢΩⱼₖ − ∂ⱼΩᵢₖ = ∂ₖΩⱼᵢ. -/
structure IsKahler : Prop where
  smooth : ∀ p i j y, y ∈ (chartAt B p).target →
    ContDiffAt ℝ 1 (fun z => g.skewMatrix b p z i j) y
  closed : ∀ p y, y ∈ (chartAt B p).target → ∀ i j k,
    fderiv ℝ (fun z => g.skewMatrix b p z j k) y (b i) -
      fderiv ℝ (fun z => g.skewMatrix b p z i k) y (b j) =
        fderiv ℝ (fun z => g.skewMatrix b p z j i) y (b k)

include hu in
private theorem invertible (p : S) (y : B) (hy : y ∈ (chartAt B p).target) :
    (g.skewMatrix b p y).det ≠ 0 := by
  have h := Matrix.det_ne_zero_of_right_inverse
    (g.inverse_basis b hu p _ ((chartAt B p).map_target hy))
  rwa [(chartAt B p).right_inv hy] at h

open Coupling Coupling.Global

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
private theorem back_eq (p s : S) (hs : s ∈ (chartAt B p).source) :
    back (B := B) p s = (D B B (chartAt B p).symm (chartAt B p s)).toLinearMap := by
  unfold back
  rw [TangentBundle.symmL_trivializationAt hs]
  change (mfderivWithin E E (chartAt B p).symm (range (id : B → B))
    (chartAt B p s)).toLinearMap = _
  rw [Set.range_id, mfderivWithin_univ]

/-- The geometric smoothness and closedness tests on arbitrary plots imply
the chart equations for the Kähler form belonging to the real metric. -/
theorem IsKahler.of_form [FiniteDimensional ℝ B]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.SmoothTwo Ω)
    (hd : Subfibrations.ClosedTwo Ω)
    (hm : ∀ s u v, g.form s (Complex.I • u) v = val Ω s ![u,v]) : g.IsKahler b := by
  have hp (p : S) := smooth_closed_plot hΩ hd (chartAt B p).open_target
    (p := (chartAt B p).symm) contMDiffOn_chart_symm
  have he (p : S) (y : B) (hy : y ∈ (chartAt B p).target) (i j : Fin d) :
      (fun z => g.skewMatrix b p z i j) =ᶠ[𝓝 y]
        fun z => -(plot Ω (chartAt B p).symm z ![b i,b j]) := by
    filter_upwards [(chartAt B p).open_target.mem_nhds hy] with z hz
    have h := back_eq p _ ((chartAt B p).map_target hz)
    rw [(chartAt B p).right_inv hz] at h
    simp only [skewMatrix, LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.comp_apply,
      LinearMap.comp_apply, minusI_apply, map_neg, LinearMap.neg_apply, hm, h]
    change _ = -val Ω ((chartAt B p).symm z) (_ ∘ ![b i,b j])
    congr 2
    ext k
    fin_cases k <;> rfl
  constructor
  · intro p i j y hy
    have h := (hp p).1.contDiffAt ((chartAt B p).open_target.mem_nhds hy)
    have q := (ContinuousAlternatingMap.apply ℝ B ℝ ![b i,b j]).contDiff.contDiffAt.comp y h
    exact (q.neg.of_le (by simp)).congr_of_eventuallyEq (he p y hy i j)
  · intro p y hy i j k
    have h := (hp p).1.contDiffAt ((chartAt B p).open_target.mem_nhds hy)
    have h₁ := extDeriv_constant_triple y (h.differentiableAt (by simp)) (b i) (b j) (b k)
    rw [(hp p).2 _ hy] at h₁
    have h₂ : (fun z => g.skewMatrix b p z j i) =ᶠ[𝓝 y]
        (fun z => plot Ω (chartAt B p).symm z ![b i,b j]) := by
      filter_upwards [he p y hy j i] with z hz
      exact hz.trans (by rw [swap_two, neg_neg])
    rw [(he p y hy j k).fderiv_eq, (he p y hy i k).fderiv_eq, h₂.fderiv_eq,
      fderiv_fun_neg, fderiv_fun_neg, neg_apply, neg_apply]
    change (0 : ℝ) = _ at h₁
    linarith

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [FiniteDimensional ℝ B] [T2Space S] [CompactSpace S]

/-- The cover and the finite atlas are obtained from the measure of the
same covariant tensor that defines the inverse Kähler form. -/
def cover (n : ℕ) : VolumeCover (g.volume b n) b.addHaar S :=
  VolumeCover.fromJacobians _ _ (g.inverseDensity b n)

def atlas (n : ℕ) : VolumeAtlas (g.volume b n) b.addHaar :=
  (g.cover b n).inBasis b

omit [T2Space S] [CompactSpace S] in
private theorem weighted_inverse (p s : S) (hs : s ∈ (chartAt B p).source)
    (M : B →L[ℝ] B →L[ℝ] ℝ) :
    ((g.cover b n).patch p).jac s *
      (∑ j, ∑ k, KahlerMatrix.weighted (g.skewMatrix b p) n.factorial j k
        (chartAt B p s) * M (b j) (b k)) =
      ∑ j, ∑ k, (g.skewMatrix b p (chartAt B p s))⁻¹ j k * M (b j) (b k) := by
  have hj : ((g.cover b n).patch p).jac s = (g.density b n p s)⁻¹ :=
    indicator_of_mem hs _
  rw [hj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold KahlerMatrix.weighted
  rw [← mul_assoc (n.factorial : ℝ), g.root_density b p s hs, mul_assoc, inv_mul_cancel_left₀
    (g.density_pos b n p s hs).ne']

/-- The weighted inverse coefficients, their regularity and their
divergence are all determined by the Kähler metric. -/
def balanced (hunit : ∀ s i j, g.form s (realFrame (fr s) i) (realFrame (fr s) j) =
    if i = j then 1 else 0) (hk : g.IsKahler b) : Balanced (g.atlas b n) n where
  D i := KahlerMatrix.weighted (g.skewMatrix b ((g.cover b n).index i)) n.factorial
  v i s r := forward (B := B) ((g.cover b n).index i) s (fr s r)
  w i s r := forward (B := B) ((g.cover b n).index i) s (Complex.I • fr s r)
  smooth i j l y hy := KahlerMatrix.smooth_weighted
    (A := g.skewMatrix b ((g.cover b n).index i)) (fun a c => hk.smooth _ a c y hy)
    (g.invertible b hunit _ y hy) _ _ _
  closed i l y hy := by
    let p := (g.cover b n).index i
    have hy' : y ∈ (chartAt B p).target := hy
    apply KahlerMatrix.divergence_zero (A := g.skewMatrix b p)
      (fun a c => hk.smooth p a c y hy') (g.invertible b hunit p y hy') b _ _ (hk.closed p y hy')
    have h := g.inverse_skew b hunit p _ ((chartAt B p).map_target hy')
    rwa [(chartAt B p).right_inv hy'] at h
  inverse i s hs M :=
    (g.weighted_inverse b (n := n) ((g.cover b n).index i) s hs M).trans
      (g.contraction_bivector b hunit _ s hs M)

/-- Starting with a Kähler metric and a pointwise unitary basis, the
constructed balanced atlas realizes that frame in the sense of §4. -/
theorem frameCharts [IsManifold 𝓘(ℂ, B) 1 S] [FiniteDimensional ℂ B]
    (hk : g.IsKahler b) :
    Graphs.Hamiltonian.FrameCharts (g.balanced b hu hk) fr := by
  have hf (p s : S) (hs : s ∈ (chartAt B p).source) (v : B) :
      D B B (chartAt B p).symm (chartAt B p s) (forward (B := B) p s v) = v := by
    change (D B B (chartAt B p).symm (chartAt B p s)).toLinearMap _ = v
    rw [← back_eq p s hs]
    exact (trivializationAt B (TangentSpace E) p).symmL_continuousLinearMapAt
      (R := ℝ) hs v
  constructor
  · intro i
    exact contMDiffOn_chart_symm
  · intro i s hs
    let p := (g.cover b n).index i
    have h : s ∈ (chartAt B p).source := hs
    apply ((g.inverseDensity b n p).regular s h).congr
    intro y hy
    exact indicator_of_mem hy _
    exact indicator_of_mem h _
  · intro i s hs r
    exact hf ((g.cover b n).index i) s hs _
  · intro i s hs r
    exact hf ((g.cover b n).index i) s hs _

end MetricTensor

end NonlinearBKNMorphism.Bochner
