import ComplexFiberBundle.Geometry.KahlerFibrations.CscKScalarVariation
import Batteries.Tactic.OpenPrivate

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

open private trace_deriv rate_change derivative_tensor wdiv_regular
  from ComplexFiberBundle.Geometry.KahlerFibrations.CscKScalarVariation

/-- In a moving frame the variation of minus the trace is the spatial
derivative of that scalar minus the contraction of the correction tensor. -/
theorem trace_variation_general {t : ℝ} {A B : ℝ → Coord n → Bilinear n} {x : Coord n}
    (W : Coord n → Coord n) (P Q : Bilinear n)
    (htA : HasDerivAt (fun s => A s x) P t) (htB : HasDerivAt (fun s => B s x) Q t)
    (hInv : ∀ᶠ s in 𝓝 t, (A s x).IsInvertible)
    (hxInv : ∀ᶠ z in 𝓝 x, (A t z).IsInvertible)
    (hA : DifferentiableAt ℝ (A t) x) (hB : DifferentiableAt ℝ (B t) x)
    (hP : ∀ v w, P v w = fderiv ℝ (A t) x (W x) v w +
      A t x (fderiv ℝ W x v) w + A t x v (fderiv ℝ W x w))
    (C : Bilinear n) (hC : ∀ v w, C v w = Q v w -
      (fderiv ℝ (B t) x (W x) v w + B t x (fderiv ℝ W x v) w + B t x v (fderiv ℝ W x w))) :
    HasDerivAt (fun s => -traceA (A s x) (B s x))
      (fderiv ℝ (fun z => -traceA (A t z) (B t z)) x (W x) - traceA (A t x) C) t := by
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (A t x) :=
    hxInv.self_of_nhds.contDiffAt_map_inverse
  have hd : DifferentiableAt ℝ (fun z => -traceA (A t z) (B t z)) x := by
    unfold traceA
    apply DifferentiableAt.neg
    apply DifferentiableAt.fun_sum
    intro ij _
    apply DifferentiableAt.mul
    · have hh := ((hi.differentiableAt (by simp)).comp x hA).clm_apply
        (differentiableAt_const (delta ij.1))
      exact (differentiableAt_const _).mul ((delta ij.2).differentiableAt.comp x hh)
    · exact (hB.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
  have ht : Tendsto (fun s : ℝ => x + s • W x) (𝓝 0) (𝓝 x) := by
    have h : Continuous (fun s : ℝ => x + s • W x) := by fun_prop
    simpa only [zero_smul,add_zero] using h.tendsto 0
  have h₁ := directionalDeriv (F := Bilinear n) (f := A t) hA (W x)
  have h₂ := directionalDeriv (F := Bilinear n) (f := B t) hB (W x)
  have h₃ := (trace_deriv (A := fun s : ℝ => A t (x + s • W x))
    (B := fun s : ℝ => B t (x + s • W x)) h₁ h₂ (ht.eventually hxInv)).neg
  rw [zero_smul,add_zero] at h₃
  have h₄ := directionalDeriv (f := fun z => -traceA (A t z) (B t z)) hd (W x)
  apply (trace_deriv htA htB hInv).neg.congr_deriv
  rw [rate_change hInv.self_of_nhds (fderiv ℝ W x) hP hC,← h₃.unique h₄]
  ring

variable {U : Set (Coord n)} {η : ℝ → Coord n → Bilinear n} {t : ℝ}
  {W : Coord n → Coord n} {x : Coord n}

/-- Linearization of scalar curvature at an arbitrary Kähler metric.
The first term is the spatial transport of scalar curvature by the
variation field. No constancy of the scalar curvature is needed. -/
theorem scalar_variation_general (hU : IsOpen U) (hη : LocalKahler U (η t))
    (hw : ContDiffOn ℝ ∞ W U)
    (hvar : ∀ y ∈ U, ∀ v w, HasDerivAt (fun s => η s y v w)
      (exteriorOne (fun z => η t z (W z)) y v w) t)
    {x : Coord n} (hx : x ∈ U)
    (hs : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => η p.1 p.2) (t,x)) :
    HasDerivAt (fun s => scalar (η s) x)
      (fderiv ℝ (scalar (η t)) x (W x) -
        traceA (η t x) (localExterior (variationCovector (η t) W) x)) t := by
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
  refine trace_variation_general (A := η) (B := B) W P Q htA htB
    (htA.continuousAt.eventually hi.eventually_nhds)
    (ha'.continuousAt.eventually hi.eventually_nhds) ha' hB
    (cartan_kahler hU hx hη hdw) (localExterior (variationCovector A W) x) ?_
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
