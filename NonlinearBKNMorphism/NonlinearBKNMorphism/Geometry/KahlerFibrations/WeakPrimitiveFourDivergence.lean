import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveFourCoefficients

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

private def sharpAxis (A : Bilinear n) (i : Idx n) :=
  ContinuousLinearMap.inverse A (delta i)

private lemma lowerSharp {A : Bilinear n} (ha : A.IsInvertible) (i : Idx n) :
    A (sharpAxis A i) = delta i := by
  obtain ⟨e, rfl⟩ := ha
  unfold sharpAxis
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply _

private lemma expandAxis (A : Bilinear n) (j : Idx n) :
    ∑ i, poisson A i j • realFrame n i = sharpAxis A j :=
  (realFrame n).sum_repr _

private lemma skewReal {A : Bilinear n} (ha : ∀ a, A a a = 0) (u v : Coord n) :
    A v u = - A u v := by
  have h := ha (u + v)
  simp only [map_add, add_apply, ha, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma skewPoisson {A : Bilinear n} (hi : A.IsInvertible)
    (ha : ∀ a, A a a = 0) (i j : Idx n) : poisson A j i = -poisson A i j := by
  have h := skewReal ha (sharpAxis A i) (sharpAxis A j)
  rw [lowerSharp hi, lowerSharp hi] at h
  exact h

private def inverseTable (A : Bilinear n) : Matrix (Idx n) (Idx n) ℝ :=
  Matrix.of (poisson A)

private lemma table_mul {A : Bilinear n} (ha : A.IsInvertible) :
    formMatrix A * inverseTable A = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have h := congrArg (A.flip (realFrame n i)) (expandAxis A j)
  simp only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.flip_apply, lowerSharp ha] at h
  change (∑ k, A (realFrame n k) (realFrame n i) * poisson A k j) = _
  simp_rw [mul_comm _ (poisson A _ j)]
  rw [h]
  simp [delta, Matrix.one_apply, Finsupp.single_apply]

private lemma table_nz {A : Bilinear n} (ha : A.IsInvertible) :
    (formMatrix A).det ≠ 0 := by
  have h := congrArg Matrix.det (table_mul ha)
  rw [Matrix.det_mul, Matrix.det_one] at h
  intro e
  simp [e] at h

private lemma table_smooth (n : ℕ) :
    ContDiff ℝ ∞ (fun A : Bilinear n => (formMatrix A).det) := by
  simp_rw [Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  intro i _
  exact (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const

private lemma density_regular {A : Bilinear n} (ha : A.IsInvertible) :
    ContDiffAt ℝ ∞ (symplecticDensity (n := n)) A :=
  ((table_smooth n).contDiffAt.abs (table_nz ha)).sqrt (abs_ne_zero.mpr (table_nz ha))

open Polynomial in
private lemma jacobiOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • M).det) M.trace 0 := by
  let p := Matrix.det (1 + (X : ℝ[X]) • M.map C)
  have h (t : ℝ) : p.eval t = (1 + t • M).det := by
    unfold p
    rw [← coe_evalRingHom, RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    rcases eq_or_ne i j with hij | hij <;> simp [hij] <;> exact mul_comm _ _
  rw [← Matrix.derivative_det_one_add_X_smul]
  exact (p.hasDerivAt 0).congr_of_eventuallyEq (Eventually.of_forall fun t => (h t).symm)

/-- Inserting a tangent vector into the logarithmic derivative of the
determinant pairs it against the inverse form. -/
private lemma table_variation {A : Bilinear n} (ha : A.IsInvertible) (B : Bilinear n) :
    HasDerivAt (fun t : ℝ => (formMatrix (A + t • B)).det)
      ((formMatrix A).det * ∑ i, B (sharpAxis A i) (realFrame n i)) 0 := by
  let T := inverseTable A * formMatrix B
  have tr : T.trace = ∑ i, B (sharpAxis A i) (realFrame n i) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply,T, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hh := congrArg (B.flip (realFrame n i)) (expandAxis A i)
    simp only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.flip_apply] at hh
    exact hh
  rw [← tr]
  refine ((jacobiOne T).const_mul (formMatrix A).det).congr_of_eventuallyEq ?_
  filter_upwards with t
  rw [← Matrix.det_mul]
  congr 1
  simp only [T, mul_add, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, table_mul ha, one_mul]
  ext i j
  rfl

private lemma absVariation {f : ℝ → ℝ} {c : ℝ} (hd : HasDerivAt f (f 0 * c) 0)
    (hn : f 0 ≠ 0) : HasDerivAt (fun t => |f t|) (|f 0| * c) 0 := by
  rcases lt_or_gt_of_ne hn with h|h
  · rw [abs_of_neg h, neg_mul]
    refine hd.neg.congr_of_eventuallyEq ?_
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds h)] with t ht
    exact abs_of_neg ht
  · rw [abs_of_pos h]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h)] with t ht
    exact abs_of_pos ht

private lemma lineVelocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E) : HasDerivAt (fun t : ℝ => A + t • B) B 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id (0 : ℝ)).smul_const B).const_add A

private lemma density_variation {A : Bilinear n} (ha : A.IsInvertible) (B : Bilinear n) :
    fderiv ℝ symplecticDensity A B =
      (symplecticDensity A / 2) * ∑ i, B (sharpAxis A i) (realFrame n i) := by
  have e : A + (0 : ℝ) • B = A := by
    ext a b
    change A a b + (0 : ℝ) * B a b = A a b
    simp
  let f := fun t : ℝ => (formMatrix (A + t • B)).det
  let c := ∑ i, B (sharpAxis A i) (realFrame n i)
  have nz : f 0 ≠ 0 := by simpa only [f,e] using table_nz ha
  have d : HasDerivAt f (f 0 * c) 0 := by
    simpa only [f, c, e] using table_variation ha B
  have hl := lineVelocity A B
  have hd := ((density_regular ha).differentiableAt (by simp)).hasFDerivAt
  have h := (hd.comp_hasDerivAt_of_eq 0 hl e.symm).unique
    ((absVariation d nz).sqrt (abs_ne_zero.mpr nz))
  have hp : 0 < Real.sqrt |f 0| := Real.sqrt_pos.mpr (abs_pos.mpr nz)
  have hz : symplecticDensity A = Real.sqrt |f 0| := by simp only [f, e, symplecticDensity]
  rw [h, hz]
  change |f 0| * c / (2 * Real.sqrt |f 0|) = Real.sqrt |f 0| / 2 * c
  field_simp
  rw [Real.sq_sqrt (abs_nonneg _), mul_comm]

variable {om : Forms n Y} (ho : Kahler om) (c : Patch n Y) {x : Coord n}

private lemma eval_const_derivative {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : E → F →L[ℝ] G} {z : E} (ha : DifferentiableAt ℝ A z)
    (u : E) (b : F) :
    fderiv ℝ (fun y => A y b) z u = fderiv ℝ A z u b := by
  rw [fderiv_clm_apply ha (differentiableAt_const b)]
  simp

private lemma dskew {A : Coord n → Bilinear n} (ha : DifferentiableAt ℝ A x)
    (halt : ∀ᶠ y in 𝓝 x, ∀ w, A y w w = 0)
    (u a b : Coord n) : fderiv ℝ A x u b a = -fderiv ℝ A x u a b := by
  apply skewReal _ a b
  intro v
  have ht : (fun y => A y v v) =ᶠ[𝓝 x] fun _ => 0 := halt.mono fun y hy => hy v
  have he := DFunLike.congr_fun (ht.fderiv_eq (𝕜 := ℝ)) u
  rw [eval_const_derivative (ha.clm_apply (differentiableAt_const v)),
    eval_const_derivative ha, fderiv_fun_const] at he
  exact he

include ho in
private lemma dpoisson (hx : x ∈ c.dom) (i j : Idx n) (u : Coord n) :
    fderiv ℝ (fun y => poisson (om c y) i j) x u =
      fderiv ℝ (om c) x u (sharpAxis (om c x) j) (sharpAxis (om c x) i) := by
  let V := fun z => sharpAxis (om c z) j
  have hA := (ho.1 c).1.contDiffAt (c.openDom.mem_nhds hx)
  have ha := hA.differentiableAt (by simp)
  have ht : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (om c x) :=
    (kahler_invertible ho c hx).contDiffAt_map_inverse
  have hv : DifferentiableAt ℝ V x :=
    ((ht.comp x hA).clm_apply (contDiffAt_const (c := delta j))).differentiableAt (by simp)
  have he : (fun y => om c y (V y)) =ᶠ[𝓝 x] fun _ => delta j :=
    by
      filter_upwards [c.openDom.mem_nhds hx] with y hy
      exact lowerSharp (kahler_invertible ho c hy) j
  have hg := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) u
  rw [fderiv_clm_apply ha hv, fderiv_fun_const] at hg
  have hj := DFunLike.congr_fun hg (sharpAxis (om c x) i)
  change om c x (fderiv ℝ V x u) (sharpAxis (om c x) i) +
    fderiv ℝ (om c) x u (V x) (sharpAxis (om c x) i) = 0 at hj
  rw [skewReal ((ho.1 c).2.2 x hx).1 (sharpAxis _ i), lowerSharp (kahler_invertible ho c hx)] at hj
  change fderiv ℝ (delta i ∘ V) x u = _
  rw [fderiv_comp x (delta i).differentiableAt hv, (delta i).fderiv]
  change delta i (fderiv ℝ V x u) = _
  symm
  apply eq_of_sub_eq_zero
  rw [sub_eq_add_neg,add_comm]
  exact hj

private lemma expandSharp (A : Bilinear n) (j : Idx n) (p : Covector n) :
    ∑ i, poisson A i j * p (realFrame n i) = p (sharpAxis A j) := by
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg p (expandAxis A j)

private lemma closed_sum {A : Bilinear n} (hi : A.IsInvertible)
    (ha : ∀ a, A a a = 0) (D : Coord n →L[ℝ] Bilinear n)
    (hs : ∀ u a b, D u b a = -D u a b)
    (hd : ∀ a b c, D a b c + D b c a + D c a b = 0) (j : Idx n) :
    2 * (∑ i, D (realFrame n i) (sharpAxis A j) (sharpAxis A i)) +
      (∑ i, D (sharpAxis A j) (sharpAxis A i) (realFrame n i)) = 0 := by
  let e := realFrame n
  let v := sharpAxis A
  have he : (∑ i, D (v i) (e i) (v j)) = ∑ i, D (e i) (v j) (v i) := by
    have a (i : Idx n) : D (v i) (e i) (v j) = ∑ k, poisson A k i * D (e k) (e i) (v j) := by
      have h := congrArg (fun u => D u (e i) (v j)) (expandAxis A i)
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul] at h
      exact h.symm
    have b (i : Idx n) : D (e i) (v j) (v i) = ∑ k, poisson A k i * D (e i) (v j) (e k) :=
      (expandSharp A i (D (e i) (v j))).symm
    simp_rw [a, b]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [skewPoisson hi ha k i, hs (e i) (v j), neg_mul_neg]
  have h := Finset.sum_eq_zero (s := Finset.univ) fun i _ => hd (e i) (v j) (v i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, he] at h
  change 2 * (∑ i, D (e i) (v j) (v i)) + (∑ i, D (v j) (v i) (e i)) = 0
  linarith

include ho in
theorem density_smooth_four (hx : x ∈ c.dom) :
    ContDiffAt ℝ ∞ (fun y => symplecticDensity (om c y)) x :=
  (density_regular (kahler_invertible ho c hx)).comp x
    ((ho.1 c).1.contDiffAt (c.openDom.mem_nhds hx))

include ho in
private lemma poisson_regular (i j : Idx n) (hx : x ∈ c.dom) :
    ContDiffAt ℝ ∞ (fun z => poisson (om c z) i j) x := by
  simp_rw [poisson_contraction]
  exact contDiffAt_const.mul (contractionCoeff_smooth ho c (j,i) hx)

private def weightP (A : Bilinear n) (i j : Idx n) := symplecticDensity A * poisson A i j

include ho in
private theorem div_weightP (hx : x ∈ c.dom) (j : Idx n) :
    (∑ i, fderiv ℝ (fun y => weightP (om c y) i j) x (realFrame n i)) = 0 := by
  have hi := kahler_invertible ho c hx
  have hk := (ho.1 c).2.2 x hx
  have ha := ((ho.1 c).1.contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp)
  have hs := dskew ha (by
    filter_upwards [c.openDom.mem_nhds hx] with y hy
    exact ((ho.1 c).2.2 y hy).1)
  have hsum := closed_sum hi hk.1 (fderiv ℝ (om c) x) hs hk.2.2.2 j
  let p := fderiv ℝ (fun y => symplecticDensity (om c y)) x
  have hw (i : Idx n) :
      fderiv ℝ (fun y => weightP (om c y) i j) x (realFrame n i) =
        symplecticDensity (om c x) * fderiv ℝ (om c) x (realFrame n i)
          (sharpAxis (om c x) j) (sharpAxis (om c x) i) +
          poisson (om c x) i j * p (realFrame n i) := by
    unfold weightP
    rw [fderiv_fun_mul ((density_smooth_four ho c hx).differentiableAt (by simp))
      ((poisson_regular ho c i j hx).differentiableAt (by simp))]
    simp only [add_apply, smul_apply,
      smul_eq_mul, dpoisson ho c hx]
    rfl
  simp_rw [hw]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, expandSharp]
  have hp : p = (fderiv ℝ symplecticDensity (om c x)).comp (fderiv ℝ (om c) x) :=
    fderiv_comp x ((density_regular hi).differentiableAt (by simp)) ha
  rw [hp, ContinuousLinearMap.comp_apply, density_variation hi]
  linear_combination symplecticDensity (om c x) / 2 * hsum

include ho in
private lemma weightP_smooth (hx : x ∈ c.dom) (i j : Idx n) :
    ContDiffAt ℝ ∞ (fun y => weightP (om c y) i j) x :=
  (density_smooth_four ho c hx).mul (poisson_regular ho c i j hx)

include ho in
theorem weightedFour_smooth (hx : x ∈ c.dom) (i j k l : Idx n) :
    ContDiffAt ℝ ∞ (fun y => weightedFour (om c y) i j k l) x := by
  have P (a b : Idx n) := poisson_regular ho c a b hx
  exact (density_smooth_four ho c hx).mul
    ((((P i j).mul (P k l)).sub ((P i k).mul (P j l))).add ((P i l).mul (P j k)))

private def weightPair (A : Bilinear n) (i j k l : Idx n) := weightP A i j * poisson A k l

include ho in
private lemma div_weightPair (hx : x ∈ c.dom) (j k l : Idx n) :
    (∑ i, fderiv ℝ (fun y => weightPair (om c y) i j k l) x (realFrame n i)) =
      symplecticDensity (om c x) * fderiv ℝ (om c) x (sharpAxis (om c x) j)
        (sharpAxis (om c x) l) (sharpAxis (om c x) k) := by
  let p := fderiv ℝ (fun y => poisson (om c y) k l) x
  have h (i : Idx n) :
      fderiv ℝ (fun y => weightPair (om c y) i j k l) x (realFrame n i) =
      symplecticDensity (om c x) * (poisson (om c x) i j * p (realFrame n i)) +
      poisson (om c x) k l * fderiv ℝ (fun y => weightP (om c y) i j) x (realFrame n i) := by
    unfold weightPair
    rw [fderiv_fun_mul ((weightP_smooth ho c hx i j).differentiableAt (by simp))
      ((poisson_regular ho c k l hx).differentiableAt (by simp))]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [← mul_assoc]
    rfl
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, div_weightP ho c hx,
    mul_zero, add_zero, expandSharp]
  unfold p
  rw [dpoisson ho c hx]

include ho in
/-- The density times the second exterior power of the inverse Kähler
form has zero divergence in real coordinates. -/
theorem weightedFour_divergence (hx : x ∈ c.dom) (j k l : Idx n) :
    (∑ i, fderiv ℝ (fun y => weightedFour (om c y) i j k l) x (realFrame n i)) = 0 := by
  have he (A : Bilinear n) (i : Idx n) : weightedFour A i j k l =
      weightPair A i j k l - weightPair A i k j l + weightPair A i l j k := by
    unfold weightedFour fourCoeff weightPair weightP
    ring
  have hd (a b d e : Idx n) : DifferentiableAt ℝ
      (fun y => weightPair (om c y) a b d e) x :=
    ((weightP_smooth ho c hx a b).mul (poisson_regular ho c d e hx)).differentiableAt (by simp)
  have h (i : Idx n) : fderiv ℝ (fun y => weightedFour (om c y) i j k l) x (realFrame n i) =
      fderiv ℝ (fun y => weightPair (om c y) i j k l) x (realFrame n i) -
      fderiv ℝ (fun y => weightPair (om c y) i k j l) x (realFrame n i) +
      fderiv ℝ (fun y => weightPair (om c y) i l j k) x (realFrame n i) := by
    simp_rw [he]
    rw [fderiv_fun_add ((hd i j k l).fun_sub (hd i k j l)) (hd i l j k),
      fderiv_fun_sub (hd i j k l) (hd i k j l)]
    rfl
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, div_weightPair ho c hx,
    div_weightPair ho c hx, div_weightPair ho c hx]
  let v := sharpAxis (om c x)
  have ha := ((ho.1 c).1.contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp)
  have hs := dskew ha (by
    filter_upwards [c.openDom.mem_nhds hx] with y hy
    exact ((ho.1 c).2.2 y hy).1)
  have hg := ((ho.1 c).2.2 x hx).2.2.2 (v j) (v l) (v k)
  rw [hs (v k) (v l) (v j)] at hg
  linear_combination symplecticDensity (om c x) * hg


include ho in
lemma weightedFour_skew₁ (hx : x ∈ c.dom) (i j k l : Idx n) :
    weightedFour (om c x) j i k l = -weightedFour (om c x) i j k l := by
  unfold weightedFour fourCoeff
  rw [skewPoisson (kahler_invertible ho c hx) ((ho.1 c).2.2 x hx).1 i j]
  ring

include ho in
lemma weightedFour_skew₂ (hx : x ∈ c.dom) (i j k l : Idx n) :
    weightedFour (om c x) i j l k = -weightedFour (om c x) i j k l := by
  unfold weightedFour fourCoeff
  rw [skewPoisson (kahler_invertible ho c hx) ((ho.1 c).2.2 x hx).1 k l]
  ring

include ho in
lemma weightedFour_skew₃ (hx : x ∈ c.dom) (i j k l : Idx n) :
    weightedFour (om c x) k j i l = -weightedFour (om c x) i j k l := by
  have h := skewPoisson (kahler_invertible ho c hx) ((ho.1 c).2.2 x hx).1
  unfold weightedFour fourCoeff
  rw [h j k, h i k, h i j]
  ring

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
end
