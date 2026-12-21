import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKRealCoordinates
import NonlinearBKNMorphism.Geometry.Mabuchi.DensityDivergence

noncomputable section
open Filter Set
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {U : Set (Coord n)}

theorem local_invertible {A : Coord n → Bilinear n} (hA : LocalKahler U A)
    {x} (hx : x ∈ U) : (A x).IsInvertible := by
  let B := A x
  have hi : Function.Injective B.toLinearMap := by
    intro u v he
    change B u = B v at he
    by_contra hn
    have hh : 0 < B (u-v) (Complex.I • (u-v)) :=
      (hA.2.2 x hx).2.2.1 _ (sub_ne_zero.mpr hn)
    rw [map_sub, he, sub_self] at hh
    exact (lt_irrefl (0 : ℝ)) hh
  have hs : Function.Surjective B.toLinearMap := by
    intro p
    let ℓ := p.comp (Complex.I • ContinuousLinearMap.id ℝ (Coord n))
    refine ⟨kahlerGradientIn B ℓ,?_⟩
    apply ContinuousLinearMap.ext
    intro v
    change B (kahlerGradientIn B ℓ) v = p v
    have h := (kahlerGradientIn_spec (hA.2.2 x hx).2.2.1 ℓ).2 (-(Complex.I • v))
    simpa only [ℓ, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul,
      neg_neg] using h
  let e := LinearEquiv.ofBijective B.toLinearMap ⟨hi, hs⟩
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

private abbrev Tab (n : ℕ) := Idx n → Idx n → ℝ

private def logGram (a : Tab n) := Real.log (Real.sqrt |(Matrix.of a).det|)

private theorem logGram_regular {a : Tab n} (ha : (Matrix.of a).det ≠ 0) :
    ContDiffAt ℝ ∞ logGram a := by
  have hd : ContDiff ℝ ∞ (fun M : Tab n => (Matrix.of M).det) := by
    simp_rw [Matrix.det_apply']
    apply ContDiff.sum
    intro σ _
    apply ContDiff.mul contDiff_const
    apply contDiff_prod
    intro i _
    exact (contDiff_apply ℝ (fun _ : Idx n => ℝ) _).comp
      (contDiff_apply ℝ (fun _ : Idx n => Idx n → ℝ) _)
  exact ((hd.contDiffAt.abs ha).sqrt (abs_ne_zero.mpr ha)).log
    (Real.sqrt_pos.mpr (abs_pos.mpr ha)).ne'

theorem logDens_smoothAt {η : ℝ → Coord n → Bilinear n} {t : ℝ} {x : Coord n}
    (hη : LocalKahler U (η t)) (hx : x ∈ U)
    (hd : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => η p.1 p.2) (t,x)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => logDens (η p.1) p.2) (t,x) := by
  let H : ℝ × Coord n → Tab n := fun p i j => formMatrix (η p.1 p.2) i j
  have hp : 0 < symplecticDensity (η t x) := (kahlerGradientIn_spec (hη.2.2 x hx).2.2.1 0).1
  have hn : (Matrix.of (H (t,x))).det ≠ 0 := abs_pos.mp (Real.sqrt_pos.mp hp)
  have hH : ContDiffAt ℝ ∞ H (t,x) := by
    refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    exact (hd.clm_apply (contDiffAt_const (c := realFrame n j))).clm_apply
      (contDiffAt_const (c := realFrame n i))
  exact (logGram_regular hn).comp (t,x) hH

private lemma slot (M N : Matrix (Idx n) (Idx n) ℝ) (hn : M.det ≠ 0)
    (C : Matrix (Idx n) (Idx n) ℝ) (hc : C = M * N ∨ C = N.transpose * M) :
    fderiv ℝ (logGram (n := n)) (fun i j => M i j) (fun i j => C i j) = N.trace / 2 := by
  let F (s : ℝ) := M + s • C
  have h0 : F 0 = M := by simp [F]
  have fD (i j : Idx n) : HasDerivAt (fun s => F s i j) (C i j) 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const (C i j)).const_add (M i j))
  have hd : HasDerivAt (fun s => (F s).det) (M.det * N.trace) 0 := by
    rcases hc with h|h
    · exact derivDetId M N F h0 (fun i j => (fD i j).congr_deriv (by rw [h]))
    · have he := derivDetId M.transpose N (fun s => (F s).transpose) (by rw [h0])
        (fun i j => (fD j i).congr_deriv (by
          rw [h,show M.transpose * N = (N.transpose * M).transpose by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]]
          rfl))
      simpa only [Matrix.det_transpose] using he
  have hn' : (F 0).det ≠ 0 := h0.symm ▸ hn
  have hD : HasDerivAt (fun s => (F s).det) ((F 0).det * (2 * (N.trace / 2))) 0 :=
    hd.congr_deriv (by rw [h0];ring)
  have hp : Real.sqrt |(F 0).det| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hn')).ne'
  have hl := (sqrt_abs_deriv hD hn').log hp
  rw [mul_div_cancel_left₀ _ hp] at hl
  have htab : HasDerivAt (fun s i j => F s i j) (fun i j => C i j) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => fD i j
  have hr := ((logGram_regular (n := n) (a := fun i j => M i j) hn).differentiableAt
    (by simp)).hasFDerivAt
  exact (hr.comp_hasDerivAt_of_eq 0 htab (by rw [h0])).unique hl

/-- Variation of logarithmic volume under a Lie derivative of the
Kähler form. Only its value at time t must be Kähler on the entire
chart, and the time derivatives need only be known at the point x. -/
theorem logDens_variation {η : ℝ → Coord n → Bilinear n} {t : ℝ}
    {W : Coord n → Coord n}
    (hU : IsOpen U) (hη : LocalKahler U (η t)) (hw : ContDiffOn ℝ ∞ W U)
    {x : Coord n} (hx : x ∈ U)
    (hvar : ∀ v w, HasDerivAt (fun s => η s x v w)
      (exteriorOne (fun z => η t z (W z)) x v w) t) :
    HasDerivAt (fun s => logDens (η s) x) (wdiv (η t) W x) t := by
  let B := fderiv ℝ W x
  let M := formMatrix (η t x)
  let N := LinearMap.toMatrix (realFrame n) (realFrame n) B.toLinearMap
  let H := fun s i j => formMatrix (η s x) i j
  let V : Tab n := fun i j => fderiv ℝ (η t) x (W x) (realFrame n j) (realFrame n i)
  let C : Tab n := fun i j => (M * N) i j
  let D : Tab n := fun i j => (N.transpose * M) i j
  have hC (i j : Idx n) : C i j = η t x (B (realFrame n j)) (realFrame n i) := by
    have h := matrix_tangent (B := η t x) (C := (η t x).comp B)
      B.toLinearMap (fun _ _ => rfl)
    exact congrArg (fun A => A i j) h.symm
  have hD (i j : Idx n) : D i j = -η t x (B (realFrame n i)) (realFrame n j) := by
    have hs : M.transpose = -M := by
      ext k l
      have h := (hη.2.2 x hx).1 (realFrame n k + realFrame n l)
      simp only [map_add, add_apply, (hη.2.2 x hx).1, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
    unfold D
    rw [show N.transpose * M = -(M * N).transpose by
      rw [Matrix.transpose_mul,hs,mul_neg,neg_neg]]
    exact congrArg Neg.neg (hC j i)
  have htime : HasDerivAt H (V + C + D) t := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
      (hvar (realFrame n j) (realFrame n i)).congr_deriv ?_
    simp only [Pi.add_apply,hC,hD,cartan_contraction hη hU hw hx]
    simp only [V,B,sub_eq_add_neg,add_assoc]
  have hp : 0 < symplecticDensity (η t x) := (kahlerGradientIn_spec (hη.2.2 x hx).2.2.1 0).1
  have hn : M.det ≠ 0 := abs_pos.mp (Real.sqrt_pos.mp hp)
  have hr := ((logGram_regular (a := H t) hn).differentiableAt (by simp)).hasFDerivAt
  have hspace : HasDerivAt
      (fun s : ℝ => fun i j => formMatrix (η t (x + s • W x)) i j) V 0 := by
    have hd := (hη.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    have hh := ((directionalDeriv hd (W x)).clm_apply
      (hasDerivAt_const (0:ℝ) (realFrame n j))).clm_apply (hasDerivAt_const (0:ℝ) (realFrame n i))
    simp only [map_zero, add_zero] at hh
    exact hh
  have hlog : DifferentiableAt ℝ (logDens (η t)) x :=
    ((densityContDiffAt hη hU hx).differentiableAt (by simp)).log hp.ne'
  have hdir : fderiv ℝ logGram (H t) V = fderiv ℝ (logDens (η t)) x (W x) :=
    (hr.comp_hasDerivAt_of_eq 0 hspace (by simp only [zero_smul,add_zero];rfl)).unique
      (directionalDeriv hlog (W x))
  have hc : fderiv ℝ logGram (H t) C = N.trace / 2 := slot M N hn _ (.inl rfl)
  have hd : fderiv ℝ logGram (H t) D = N.trace / 2 := slot M N hn _ (.inr rfl)
  have htr : N.trace = rTrace B := by
    simp only [rTrace,N,Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,
      Module.Basis.coord_apply]
    rfl
  refine (hr.comp_hasDerivAt t htime).congr_deriv ?_
  rw [map_add,map_add,hdir,hc,hd,htr]
  unfold wdiv B
  ring

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
