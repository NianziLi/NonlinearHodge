import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKCurvatureVariation
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKDensityVariation
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKCartan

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
variable {n : ℕ}

private def dualAxis (A : Bilinear n) (i : Idx n) : Coord n :=
  A.inverse (delta i)

private lemma dualAxis_lower {A : Bilinear n} (ha : A.IsInvertible) (i : Idx n) :
    A (dualAxis A i) = delta i := by
  obtain ⟨e,rfl⟩ := ha
  unfold dualAxis
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply _

private lemma trace_axis (A B : Bilinear n) :
    traceA A B = 2⁻¹ * ∑ i, B (dualAxis A i) (realFrame n i) := by
  have hd (x y : Coord n) : ∑ i, delta i x * B (realFrame n i) y = B x y := by
    have ht := congrArg (fun v => B v y)
      (show ∑ i, delta i x • realFrame n i = x from (realFrame n).sum_repr x)
    simpa only [map_sum, map_smul, sum_apply,smul_apply, smul_eq_mul] using ht
  rw [traceA, Fintype.sum_prod_type]
  simp only [contractionCoeff, mul_assoc, ← Finset.mul_sum, hd,dualAxis]

/-- Differentiate the identity expressing that the moving axis is
dual to the fixed coordinate functional. -/
private theorem axis_deriv {A : ℝ → Bilinear n} {t : ℝ} {P : Bilinear n}
    (ht : HasDerivAt A P t) (hi : ∀ᶠ s in 𝓝 t, (A s).IsInvertible) (i : Idx n) :
    HasDerivAt (fun s => dualAxis (A s) i)
      (-(A t).inverse (P (dualAxis (A t) i))) t := by
  let v := fun s => dualAxis (A s) i
  have hc : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (A t) :=
    hi.self_of_nhds.contDiffAt_map_inverse
  have hv : DifferentiableAt ℝ v t :=
    ((hc.differentiableAt (by simp)).comp t ht.differentiableAt).clm_apply
      (differentiableAt_const (delta i))
  have he : HasDerivAt (fun s => A s (v s)) 0 t := by
    apply (hasDerivAt_const t (delta i)).congr_of_eventuallyEq
    filter_upwards [hi] with s hs
    exact dualAxis_lower hs i
  have hz := (ht.clm_apply hv.hasDerivAt).unique he
  apply hv.hasDerivAt.congr_deriv
  rw [← map_neg,eq_comm,hi.self_of_nhds.inverse_apply_eq]
  exact (eq_neg_of_add_eq_zero_right hz).symm

private def rate (A B P Q : Bilinear n) : ℝ :=
  2⁻¹ * ∑ i, (Q (dualAxis A i) (realFrame n i) -
    B (A.inverse (P (dualAxis A i))) (realFrame n i))

private theorem trace_deriv {A B : ℝ → Bilinear n} {t : ℝ} {P Q : Bilinear n}
    (ha : HasDerivAt A P t) (hb : HasDerivAt B Q t)
    (hi : ∀ᶠ s in 𝓝 t, (A s).IsInvertible) :
    HasDerivAt (fun s => traceA (A s) (B s)) (rate (A t) (B t) P Q) t := by
  simp_rw [trace_axis, rate]
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro i _
  have he := (hb.clm_apply (axis_deriv ha hi i)).clm_apply
    (hasDerivAt_const t (realFrame n i))
  simpa only [map_neg,add_apply,neg_apply,map_zero,add_zero, sub_eq_add_neg] using he

/-- Variation of the inverse on a basis element. This includes the two
terms for a moving frame, in addition to the spatial derivative. -/
private lemma axis_change {A P R : Bilinear n} (hA : A.IsInvertible)
    (D : EndR n) (hp : ∀ v w, P v w = R v w + A (D v) w + A v (D w)) (i : Idx n) :
    A.inverse (P (dualAxis A i)) =
      A.inverse (R (dualAxis A i)) + D (dualAxis A i) +
      ∑ j, delta i (D (realFrame n j)) • dualAxis A j := by
  have he : P (dualAxis A i) = R (dualAxis A i) + A (D (dualAxis A i)) +
      ∑ j, delta i (D (realFrame n j)) • delta j := by
    ext w
    rw [hp,dualAxis_lower hA]
    simp only [add_apply,sum_apply,smul_apply,smul_eq_mul]
    have hh := congrArg (fun u => delta i (D u))
      (show ∑ j, delta j w • realFrame n j = w from (realFrame n).sum_repr w)
    simp only [map_sum,map_smul,smul_eq_mul] at hh
    simp_rw [mul_comm (delta i _)]
    rw [hh]
  have hc (v : Coord n) : A.inverse (A v) = v := hA.inverse_apply_eq.mpr rfl
  rw [he,map_add,map_add,hc,map_sum]
  simp only [map_smul,dualAxis]

private lemma trace_change {A P R : Bilinear n} (hA : A.IsInvertible)
    (D : EndR n) (hp : ∀ v w, P v w = R v w + A (D v) w + A v (D w))
    (B : Bilinear n) :
    (∑ i, B (A.inverse (P (dualAxis A i))) (realFrame n i)) =
      (∑ i, B (A.inverse (R (dualAxis A i))) (realFrame n i)) +
      (∑ i, B (D (dualAxis A i)) (realFrame n i)) +
      ∑ i, B (dualAxis A i) (D (realFrame n i)) := by
  simp only [axis_change hA D hp,map_add,map_sum,map_smul,add_apply,sum_apply,smul_apply,
    smul_eq_mul,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => delta i (D (realFrame n j)) * B (dualAxis A j) (realFrame n i))]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hh := congrArg (B (dualAxis A j))
    (show ∑ i, delta i (D (realFrame n j)) • realFrame n i = D (realFrame n j) from
      (realFrame n).sum_repr _)
  simpa only [map_sum,map_smul,smul_eq_mul] using hh

private lemma rate_change {A B P Q R S C : Bilinear n} (hA : A.IsInvertible)
    (D : EndR n) (hp : ∀ v w, P v w = R v w + A (D v) w + A v (D w))
    (hc : ∀ v w, C v w = Q v w - (S v w + B (D v) w + B v (D w))) :
    rate A B P Q = rate A B R S + traceA A C := by
  simp only [rate,trace_axis,hc,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [trace_change hA D hp B]
  ring

private theorem spatial_rate {A B : Coord n → Bilinear n} {x : Coord n}
    (hi : ∀ᶠ z in 𝓝 x, (A z).IsInvertible)
    (ha : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ B x)
    (h0 : ∀ᶠ z in 𝓝 x, traceA (A z) (B z) = traceA (A x) (B x)) (w : Coord n) :
    rate (A x) (B x) (fderiv ℝ A x w) (fderiv ℝ B x w) = 0 := by
  have ht : Tendsto (fun s : ℝ => x + s • w) (𝓝 0) (𝓝 x) := by
    have h : Continuous (fun s : ℝ => x + s • w) := by fun_prop
    simpa only [zero_smul,add_zero] using h.tendsto 0
  have h1 := directionalDeriv (F := Bilinear n) (f := A) ha w
  have h2 := directionalDeriv (F := Bilinear n) (f := B) hb w
  have h3 := trace_deriv (A := fun s : ℝ => A (x + s • w))
    (B := fun s : ℝ => B (x + s • w)) h1 h2 (ht.eventually hi)
  rw [zero_smul,add_zero] at h3
  have h4 : HasDerivAt (fun s : ℝ => traceA (A (x+s • w)) (B (x+s • w))) 0 0 :=
    (hasDerivAt_const 0 (traceA (A x) (B x))).congr_of_eventuallyEq (ht.eventually h0)
  exact h3.unique h4

/-- Vary the inverse tensor and the contracted tensor simultaneously.
An infinitesimal coordinate change contributes the spatial derivative
of their scalar contraction, which vanishes at a locally constant scalar. -/
theorem trace_variation {t : ℝ} {A B : ℝ → Coord n → Bilinear n} {x : Coord n}
    (W : Coord n → Coord n) (P Q : Bilinear n)
    (htA : HasDerivAt (fun s => A s x) P t) (htB : HasDerivAt (fun s => B s x) Q t)
    (hInv : ∀ᶠ s in 𝓝 t, (A s x).IsInvertible)
    (hxInv : ∀ᶠ z in 𝓝 x, (A t z).IsInvertible)
    (hA : DifferentiableAt ℝ (A t) x) (hB : DifferentiableAt ℝ (B t) x)
    (h0 : ∀ᶠ z in 𝓝 x, traceA (A t z) (B t z) = traceA (A t x) (B t x))
    (hP : ∀ v w, P v w = fderiv ℝ (A t) x (W x) v w +
      A t x (fderiv ℝ W x v) w + A t x v (fderiv ℝ W x w))
    (C : Bilinear n) (hC : ∀ v w, C v w = Q v w -
      (fderiv ℝ (B t) x (W x) v w + B t x (fderiv ℝ W x v) w + B t x v (fderiv ℝ W x w))) :
    HasDerivAt (fun s => -traceA (A s x) (B s x)) (-traceA (A t x) C) t := by
  apply (trace_deriv htA htB hInv).neg.congr_deriv
  rw [rate_change hInv.self_of_nhds (fderiv ℝ W x) hP hC,
    spatial_rate hxInv hA hB h0 (W x), zero_add]

variable {U : Set (Coord n)} {η : ℝ → Coord n → Bilinear n} {t : ℝ}
  {W : Coord n → Coord n} {x : Coord n}

private theorem wdiv_regular {A : Coord n → Bilinear n}
    (ha : ContDiffAt ℝ ∞ (logDens A) x) (hw : ContDiffAt ℝ ∞ W x) :
    ContDiffAt ℝ ∞ (wdiv A W) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ W) x := hw.fderiv_right (by simp)
  have hc : ContDiffAt ℝ ∞ (fderiv ℝ (logDens A)) x := ha.fderiv_right (by simp)
  apply ContDiffAt.add _ (hc.clm_apply hw)
  unfold rTrace
  apply ContDiffAt.sum
  intro i _
  exact (delta i).contDiff.contDiffAt.comp x (hd.clm_apply (contDiffAt_const (c := realFrame n i)))

private lemma derivative_tensor
    (hs : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => η p.1 p.2) (t,x))
    (P : Bilinear n)
    (hp : ∀ v w, HasDerivAt (fun s => η s x v w) (P v w) t) :
    HasDerivAt (fun s => η s x) P t := by
  have hc : ContDiffAt ℝ ∞ (fun s => η s x) t :=
    hs.comp t (f := fun s => (s,x)) (contDiffAt_id.prodMk contDiffAt_const)
  have hd := (hc.differentiableAt (by simp)).hasDerivAt
  apply hd.congr_deriv
  ext v w
  have he := (hd.clm_apply (hasDerivAt_const t v)).clm_apply (hasDerivAt_const t w)
  simpa only [map_zero,add_zero] using he.unique (hp v w)

/-- Linearization of scalar curvature at a cscK form, for any variation
given by the exterior derivative of the field contracted with that form.
Only the central time is required to be Kähler and of constant scalar curvature. -/
theorem scalar_variation (hU : IsOpen U) (hη : LocalKahler U (η t))
    (hw : ContDiffOn ℝ ∞ W U)
    (hvar : ∀ y ∈ U, ∀ v w, HasDerivAt (fun s => η s y v w)
      (exteriorOne (fun z => η t z (W z)) y v w) t)
    (hconst : ∀ y ∈ U, ∀ z ∈ U, scalar (η t) y = scalar (η t) z)
    {x : Coord n} (hx : x ∈ U)
    (hs : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => η p.1 p.2) (t,x)) :
    HasDerivAt (fun s => scalar (η s) x)
      (-traceA (η t x) (localExterior (variationCovector (η t) W) x)) t := by
  let A := η t
  let B := fun s => curv (logDens (η s))
  let P := localExterior (fun z => A z (W z)) x
  let Q := curv (wdiv A W) x
  have hi := local_invertible hη hx
  have htA : HasDerivAt (fun s => η s x) P t := derivative_tensor hs P (hvar _ hx)
  have hlog := logDens_smoothAt hη hx hs
  have htB : HasDerivAt (fun s => B s x) Q t := by
    apply curv_variation (h := fun s => logDens (η s)) (u := wdiv A W) hlog
    filter_upwards [hU.mem_nhds hx] with z hz
    exact logDens_variation hU hη hw hz (hvar z hz)
  have ha : ContDiffAt ℝ ∞ (logDens A) x :=
    hlog.comp x (f := fun y => (t,y)) (contDiffAt_const.prodMk contDiffAt_id)
  have hB := (curv_smooth ha).differentiableAt (by simp)
  have ha' := (hη.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hw' := hw.contDiffAt (hU.mem_nhds hx)
  have hdw := hw'.differentiableAt (by simp)
  refine trace_variation (A := η) (B := B) W P Q htA htB
    (htA.continuousAt.eventually hi.eventually_nhds)
    (ha'.continuousAt.eventually hi.eventually_nhds) ha' hB ?_
    (cartan_kahler hU hx hη hdw) (localExterior (variationCovector A W) x) ?_
  · filter_upwards [hU.mem_nhds hx] with z hz
    exact neg_injective (hconst z hz x hx)
  · intro v w
    have hu := wdiv_regular ha hw'
    have hu' : ContDiffAt ℝ ∞ (fderiv ℝ (wdiv A W)) x := hu.fderiv_right (by simp)
    have hdc : ContDiffAt ℝ ∞ (dc (wdiv A W)) x :=
      (contDiffAt_const (c := -(2:ℝ)⁻¹)).smul (hu'.clm_comp (contDiffAt_const (c := J n)))
    have he : localExterior (variationCovector A W) x =
        localExterior (dc (wdiv A W)) x -
          localExterior (fun z => curv (logDens A) z (W z)) x := by
      unfold variationCovector localExterior
      rw [fderiv_fun_sub (hdc.differentiableAt (by simp)) (hB.clm_apply hdw)]
      ext a b
      simp only [sub_apply,altJet_apply]
      ring
    rw [he,dc_exterior hu,sub_apply,sub_apply,cartan_curv ha hdw]

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
