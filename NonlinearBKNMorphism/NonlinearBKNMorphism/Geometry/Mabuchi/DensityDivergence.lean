import Mathlib
import NonlinearBKNMorphism.Geometry.Mabuchi.WeakPoissonForDivergence
import NonlinearBKNMorphism.Geometry.KahlerFibrations.DistributionalKahlerTrace
import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerVolumeLieDerivative

namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

open Matrix

/-- Jacobi's derivative formula for a curve with velocity M N.
The column expansion via the adjugate also covers singular M. -/
theorem derivDetId {ι : Type} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℝ) (f : ℝ → Matrix ι ι ℝ) (h0 : f 0 = M)
    (h : ∀ i j, HasDerivAt (fun t => f t i j) ((M * N) i j) 0) :
    HasDerivAt (fun t => (f t).det) (M.det * N.trace) 0 := by
  let D : ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ :=
    { (detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ).toMultilinearMap with
      cont := by
        change Continuous (fun x : ι → ι → ℝ => (Matrix.of x).det)
        exact (show Continuous (fun x : ι → ι → ℝ => Matrix.of x) from continuous_id).matrix_det }
  let g : ℝ → ι → ι → ℝ := fun t j i => f t i j
  let v : ι → ι → ℝ := fun j i => (M * N) i j
  have hg : HasDerivAt g v 0 :=
    hasDerivAt_pi.mpr (fun j => hasDerivAt_pi.mpr (fun i => h i j))
  have hp : (⇑D ∘ g) = fun t => (f t).det :=
    funext fun t => det_transpose (f t)
  have hv : D.linearDeriv (g 0) v = M.det * N.trace := by
    rw [ContinuousMultilinearMap.linearDeriv_apply, trace, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have he : g 0 = Mᵀ := by
      unfold g
      rw [h0]
      rfl
    have ha : v j = M *ᵥ (fun i => N i j) := rfl
    rw [he, ha]
    change (Mᵀ.updateRow j (M *ᵥ (fun i => N i j))).det = M.det * N j j
    rw [← Matrix.cramer_transpose_apply, transpose_transpose, cramer_eq_adjugate_mulVec,
      mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    rfl
  rw [← hp, ← hv]
  exact (D.hasFDerivAt _).comp_hasDerivAt 0 hg

end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

noncomputable section
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

variable {n : ℕ} {A : Bilinear n}

private lemma adaptedExpansion (ha : ∀ a, A a a = 0)
    (hj : ∀ a b, A (Complex.I • a) (Complex.I • b) = A a b)
    {e : Fin n → Coord n} (he : Adapted A e) (x : Coord n) :
    x = ∑ i, (A x (Complex.I • e i) • e i - A x (e i) • (Complex.I • e i)) := by
  have skew (u v : Coord n) : A v u = -A u v := by
    have h := ha (u + v)
    simp only [map_add, add_apply, ha, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  obtain ⟨a,b,hx⟩ := he.2.2 x
  have h₁ (i : Fin n) : A x (Complex.I • e i) = a i := by
    rw [hx, map_sum, sum_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hj, he.1, he.2.1]
    simp
  have h₂ (i : Fin n) : A x (e i) = - b i := by
    rw [hx, map_sum, sum_apply]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      skew (e i), he.1, he.2.1]
    simp
  simp only [h₁, h₂, neg_smul, sub_neg_eq_add, hx.symm]

/-- The real trace in the coordinate basis equals the sum over the two
directions of each complex line in an adapted orthonormal frame. -/
theorem adaptedRealTrace (ha : ∀ a, A a a = 0)
    (hj : ∀ a b, A (Complex.I • a) (Complex.I • b) = A a b)
    {e : Fin n → Coord n} (he : Adapted A e) (L : Coord n →ₗ[ℝ] Coord n) :
    (∑ i : Fin n × Bool, (realFrame n).coord i (L (realFrame n i))) =
      ∑ i : Fin n, (A (L (e i)) (Complex.I • e i) - A (L (Complex.I • e i)) (e i)) := by
  have term (i : Fin n × Bool) :
      (realFrame n).coord i (L (realFrame n i)) =
        ∑ j : Fin n, ((realFrame n).coord i (e j) * A (L (realFrame n i)) (Complex.I • e j) -
          (realFrame n).coord i (Complex.I • e j) * A (L (realFrame n i)) (e j)) := by
    have h := congrArg ((realFrame n).coord i) (adaptedExpansion ha hj he (L (realFrame n i)))
    simpa only [map_sum, map_sub, map_smul, smul_eq_mul, mul_comm] using h
  have collapse (x y : Coord n) :
      (∑ i : Fin n × Bool, (realFrame n).coord i x * A (L (realFrame n i)) y) = A (L x) y := by
    have h : (∑ i, (realFrame n).coord i x • realFrame n i) = x := (realFrame n).sum_repr x
    have h' := congrArg (fun v => A (L v) y) h
    simpa only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul] using h'
  simp_rw [term]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_sub_distrib, collapse, collapse]

end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
end

noncomputable section
open Filter MeasureTheory
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

variable {n : ℕ} {D : Set (Coord n)} {A : Coord n → Bilinear n}

private lemma det_density_ne (hA : LocalKahler D A) {z : Coord n} (hz : z ∈ D) :
    (formMatrix (A z)).det ≠ 0 := by
  have hp := (kahlerGradientIn_spec ((hA.2.2 z hz).2.2.1) 0).1
  exact abs_pos.mp (Real.sqrt_pos.mp hp)

theorem densityContDiffAt (hA : LocalKahler D A) (hD : IsOpen D) {z : Coord n}
    (hz : z ∈ D) : ContDiffAt ℝ ∞ (fun x => symplecticDensity (A x)) z := by
  have hd : ContDiffAt ℝ ∞ (fun x => (formMatrix (A x)).det) z := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    apply ContDiffAt.sum
    intro σ _
    apply ContDiffAt.mul contDiffAt_const
    have hprod (s : Finset (Fin n × Bool)) :
        ContDiffAt ℝ ∞ (fun x => ∏ i ∈ s, formMatrix (A x) (σ i) i) z := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
      | @insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        apply ContDiffAt.mul _ ih
        exact ((hA.1.contDiffAt (hD.mem_nhds hz)).clm_apply
          (contDiffAt_const (c := realFrame n i))).clm_apply (contDiffAt_const (c := realFrame n (σ i)))
    exact hprod _
  have hn := det_density_ne hA hz
  exact (hd.abs hn).sqrt (abs_ne_zero.mpr hn)

lemma sqrt_abs_deriv {f : ℝ → ℝ} {s : ℝ}
    (h : HasDerivAt f (f 0 * (2 * s)) 0) (hn : f 0 ≠ 0) :
    HasDerivAt (fun t => Real.sqrt |f t|) (Real.sqrt |f 0| * s) 0 := by
  have g : HasDerivAt (fun t => |f t|) (|f 0| * (2 * s)) 0 := by
    rcases lt_or_gt_of_ne hn with ha | ha
    · rw [abs_of_neg ha, neg_mul]
      apply h.neg.congr_of_eventuallyEq
      filter_upwards [h.continuousAt.eventually (gt_mem_nhds ha)] with x hx
      exact abs_of_neg hx
    · rw [abs_of_pos ha]
      apply h.congr_of_eventuallyEq
      filter_upwards [h.continuousAt.eventually (lt_mem_nhds ha)] with x hx
      exact abs_of_pos hx
  have h0 : Real.sqrt |f 0| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hn)).ne'
  have hs : Real.sqrt |f 0| * s = |f 0| * (2 * s) / (2 * Real.sqrt |f 0|) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) h0)).mpr
    calc
      _ = (Real.sqrt |f 0|)^2 * (2*s) := by ring
      _ = _ := by rw [Real.sq_sqrt (abs_nonneg _)]
  rw [hs]
  exact g.sqrt (abs_ne_zero.mpr hn)

lemma liftTangent {B : Bilinear n} (hp : ∀ v : Coord n, v ≠ 0 → 0 < B v (Complex.I • v))
    (C : Bilinear n) : ∃ L : Coord n →ₗ[ℝ] Coord n, ∀ v w, B (L v) w = C v w := by
  have hi : Function.Injective B.toLinearMap := by
    intro x y he
    change B x = B y at he
    by_contra hn
    have hh := hp (x-y) (sub_ne_zero.mpr hn)
    rw [map_sub, he, sub_self] at hh
    exact (lt_irrefl (0 : ℝ)) hh
  have hs : Function.Surjective B.toLinearMap := by
    intro p
    let ℓ := p.comp (Complex.I • ContinuousLinearMap.id ℝ (Coord n))
    refine ⟨kahlerGradientIn B ℓ,?_⟩
    apply ContinuousLinearMap.ext
    intro v
    change B (kahlerGradientIn B ℓ) v = p v
    have h := (kahlerGradientIn_spec hp ℓ).2 (-(Complex.I • v))
    simpa only [ℓ, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul,
      neg_neg] using h
  let F := LinearEquiv.ofBijective B.toLinearMap ⟨hi,hs⟩
  refine ⟨F.symm.toLinearMap.comp C.toLinearMap,fun v w => ?_⟩
  exact DFunLike.congr_fun (F.apply_symm_apply (C v)) w

lemma matrix_tangent {B C : Bilinear n} (L : Coord n →ₗ[ℝ] Coord n)
    (hL : ∀ v w, B (L v) w = C v w) :
    formMatrix C = formMatrix B * LinearMap.toMatrix (realFrame n) (realFrame n) L := by
  ext i j
  rw [Matrix.mul_apply]
  change C _ _ = _
  rw [← hL]
  have ht := congrArg (B.flip (realFrame n i)) ((realFrame n).sum_repr (L (realFrame n j)))
  rw [map_sum] at ht
  refine ht.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [map_smul, smul_eq_mul, LinearMap.toMatrix_apply]
  exact mul_comm _ _

lemma directionalDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Coord n → F} {z : Coord n} (h : DifferentiableAt ℝ f z) (v : Coord n) :
    HasDerivAt (fun t : ℝ => f (z + t • v)) (fderiv ℝ f z v) 0 := by
  have ha : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  have hh : HasFDerivAt f (fderiv ℝ f z) (z + (0:ℝ) • v) := by
    rw [zero_smul,add_zero]
    exact h.hasFDerivAt
  exact hh.comp_hasDerivAt 0 ha

lemma tangent_alt (hA : LocalKahler D A) (hD : IsOpen D) {z : Coord n} (hz : z ∈ D)
    (v a b : Coord n) :
    fderiv ℝ A z v a b + fderiv ℝ A z v b a = 0 := by
  have hd := (hA.1.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
  have h (p : Coord n) : fderiv ℝ A z v p p = 0 := by
    have hd' := ((directionalDeriv hd v).clm_apply (hasDerivAt_const (0:ℝ) p)).clm_apply
      (hasDerivAt_const (0:ℝ) p)
    have hd'' : HasDerivAt (fun _ : ℝ => (0:ℝ)) (fderiv ℝ A z v p p) 0 := by
      simp only [map_zero, add_zero] at hd'
      apply hd'.congr_of_eventuallyEq
      have hn : Continuous (fun t : ℝ => z + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hh : z + (0:ℝ) • v ∈ D := by simpa using hz
      filter_upwards [hn.continuousAt.eventually (hD.mem_nhds hh)] with t ht
      exact ((hA.2.2 _ ht).1 p).symm
    exact hd''.unique (hasDerivAt_const _ _)
  simpa only [map_add, add_apply, h a, h b, zero_add, add_zero, add_comm] using h (a+b)

lemma cartan_contraction (hA : LocalKahler D A) (hD : IsOpen D)
    {W : Coord n → Coord n} (hw : ContDiffOn ℝ ∞ W D)
    {z : Coord n} (hz : z ∈ D) (a b : Coord n) :
    exteriorOne (fun x => A x (W x)) z a b =
      fderiv ℝ A z (W z) a b + (A z (fderiv ℝ W z a) b - A z (fderiv ℝ W z b) a) := by
  have ha := (hA.1.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
  have hv := (hw.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
  unfold exteriorOne
  rw [(ha.hasFDerivAt.clm_apply hv.hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  linarith only [(hA.2.2 z hz).2.2.2 (W z) a b,tangent_alt hA hD hz a b (W z)]

/-- Differentiating the real volume density gives the contraction.
The factor two in Jacobi's formula for the real determinant cancels
the factor one half from differentiating its positive square root. -/
theorem density_direction (hA : LocalKahler D A) (hD : IsOpen D) {z : Coord n}
    (hz : z ∈ D) {e : Fin n → Coord n} (he : Adapted (A z) e) (v : Coord n) :
    fderiv ℝ (fun x => symplecticDensity (A x)) z v =
      symplecticDensity (A z) * ∑ j : Fin n, fderiv ℝ A z v (e j) (Complex.I • e j) := by
  have ha := (hA.1.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
  have hh := hA.2.2 z hz
  obtain ⟨L,hL⟩ := liftTangent hh.2.2.1 (fderiv ℝ A z v)
  let M := formMatrix (A z)
  let N := LinearMap.toMatrix (realFrame n) (realFrame n) L
  let F := fun t : ℝ => formMatrix (A (z + t • v))
  have h0 : F 0 = M := by simp [F,M]
  have hm : M * N = formMatrix (fderiv ℝ A z v) := (matrix_tangent L hL).symm
  have hF (i j : Fin n × Bool) :
      HasDerivAt (fun t => F t i j) ((M * N) i j) 0 := by
    rw [hm]
    have h := ((directionalDeriv ha v).clm_apply
      (hasDerivAt_const (0:ℝ) (realFrame n j))).clm_apply (hasDerivAt_const (0:ℝ) (realFrame n i))
    simp only [map_zero, add_zero] at h
    exact h
  have hd := derivDetId M N F h0 hF
  have ht : N.trace = 2 * ∑ j : Fin n, fderiv ℝ A z v (e j) (Complex.I • e j) := by
    have ht' : N.trace = ∑ i, (realFrame n).coord i (L (realFrame n i)) := by
      simp only [N,Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,Module.Basis.coord_apply]
    rw [ht', adaptedRealTrace hh.1 hh.2.1 he L, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hL,hL]
    linarith only [tangent_alt hA hD hz v (e j) (Complex.I • e j)]
  rw [ht, ← h0] at hd
  have hn : (F 0).det ≠ 0 := h0.symm ▸ det_density_ne hA hz
  have hk := sqrt_abs_deriv hd hn
  rw [h0] at hk
  exact (directionalDeriv ((densityContDiffAt hA hD hz).differentiableAt (by simp)) v).unique hk

/-- Pointwise chart divergence identity for arbitrary smooth real fields.
No holomorphy or global hypotheses on W are required. -/
theorem divergence_density (hA : LocalKahler D A) (hD : IsOpen D)
    {W : Coord n → Coord n} (hw : ContDiffOn ℝ ∞ W D)
    {z : Coord n} (hz : z ∈ D) {e : Fin n → Coord n} (he : Adapted (A z) e) :
    (∑ j : Fin n × Bool, (realFrame n).coord j
      (fderiv ℝ (fun x => symplecticDensity (A x) • W x) z (realFrame n j))) =
      symplecticDensity (A z) *
        ∑ j : Fin n, exteriorOne (fun x => A x (W x)) z (e j) (Complex.I • e j) := by
  let r := fun x => symplecticDensity (A x)
  have hr : DifferentiableAt ℝ r z :=
    (densityContDiffAt hA hD hz).differentiableAt (by simp)
  have hv := (hw.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
  have hh := hA.2.2 z hz
  have htr := adaptedRealTrace hh.1 hh.2.1 he (fderiv ℝ W z).toLinearMap
  have rankOne : (∑ i, fderiv ℝ r z (realFrame n i) * (realFrame n).coord i (W z)) =
      fderiv ℝ r z (W z) := by
    have h := congrArg (fderiv ℝ r z) ((realFrame n).sum_repr (W z))
    simpa only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply,mul_comm] using h
  have hprod : fderiv ℝ (fun x => symplecticDensity (A x) • W x) z =
      r z • fderiv ℝ W z + (fderiv ℝ r z).smulRight (W z) :=
    fderiv_smul hr hv
  simp only [hprod,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    map_add,map_smul,smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, rankOne]
  change r z * (∑ i, (realFrame n).coord i ((fderiv ℝ W z).toLinearMap (realFrame n i))) + _ = _
  rw [htr]
  unfold r
  rw [density_direction hA hD hz he]
  simp_rw [cartan_contraction hA hD hw hz]
  rw [Finset.sum_add_distrib, mul_add, add_comm]
  rfl

end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
end
