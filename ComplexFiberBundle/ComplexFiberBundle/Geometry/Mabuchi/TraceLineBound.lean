import ComplexFiberBundle.Geometry.Mabuchi.RoofDensity
import ComplexFiberBundle.Geometry.Mabuchi.DeltaLaplacian
import ComplexFiberBundle.Geometry.Mabuchi.OrbitVolumeRatio
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeOrientation
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection OrbitMinimum

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {A B : Forms n Y}


private theorem line_square {B : Bilinear n} (hb : RoofSemi B)
    (e : Coord n) (a b : ℝ) (w : Coord n) (d : ℝ) :
    let v := a • e + b • (Complex.I • e)
    2*d*B v (Complex.I • w) ≤
      (a^2+b^2)*B w (Complex.I • w) + d^2*B e (Complex.I • e) := by
  intro v
  let q := a^2 + b^2
  have he : B v (Complex.I • v) = q * B e (Complex.I • e) := by
    have hJ : Complex.I • v = a • (Complex.I • e) - b • e := by
      unfold v
      rw [smul_add,smul_comm Complex.I a,smul_comm Complex.I b,smul_smul,
        Complex.I_mul_I,neg_one_smul,smul_neg,sub_eq_add_neg]
    rw [hJ]
    unfold v q
    simp only [map_sub,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hb.alt,
      hb.skew (Complex.I • e) e]
    ring
  by_cases hq : q = 0
  · have ha : a = 0 := by unfold q at hq; nlinarith [sq_nonneg b]
    have hb' : b = 0 := by unfold q at hq; nlinarith [sq_nonneg a]
    simpa [v,ha,hb'] using mul_nonneg (sq_nonneg d) (hb.nonneg e)
  · have hp : 0 < q := lt_of_le_of_ne (by unfold q; positivity) (Ne.symm hq)
    have hm := hb.nonneg (q • w - d • v)
    rw [smul_sub,smul_comm Complex.I q,smul_comm Complex.I d] at hm
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,he,hb.symm w v] at hm
    apply le_of_mul_le_mul_left _ hp
    change q * _ ≤ q * (q * B w (Complex.I • w) + d^2 * B e (Complex.I • e))
    linarith only [hm]

/-- The Hermitian Rayleigh quotient is bounded by the complex trace.
The proof uses a sum of nonnegative squares in an adapted frame. -/
theorem line_le_trace (hA : Kahler A) (hΩ : Kahler B)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) (w : Coord n) :
    B c z w (Complex.I • w) ≤ traceA (A c z) (B c z) * A c z w (Complex.I • w) := by
  by_cases hw : w = 0
  · simp [hw]
  have ha := (hA.1 c).2.2 z hz
  have hb := (hΩ.1 c).2.2 z hz
  have hsemi := RoofSemi.of_pos hb.1 hb.2.1 hb.2.2.1
  have hsemiA := RoofSemi.of_pos ha.1 ha.2.1 ha.2.2.1
  obtain ⟨E,_,hE⟩ := smoothAdaptedChartFrame hA c
  let e := E z
  have he := hE z hz
  obtain ⟨a,b,hw'⟩ := he.2.2 w
  let v := fun i => a i • e i + b i • (Complex.I • e i)
  change w = ∑ i, v i at hw'
  let d := A c z w (Complex.I • w)
  have hd : 0 < d := ha.2.2.1 w hw
  have ha' (j : Fin n) : A c z w (Complex.I • e j) = a j := by
    rw [hw',map_sum,sum_apply]
    simp only [v,e,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,ha.2.1,he.1,he.2.1]
    simp
  have hb' (j : Fin n) : A c z w (e j) = -b j := by
    rw [hw',map_sum,sum_apply]
    simp only [v,e,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
      hsemiA.skew (Complex.I • E z _) (E z j),he.1,he.2.1]
    simp
  have hsum (C : Bilinear n) : ∑ i, C (v i) (Complex.I • w) = C w (Complex.I • w) := by
    rw [← sum_apply,← map_sum,← hw']
  have hd' : ∑ i, (a i ^ 2 + b i ^ 2) = d := by
    refine Eq.trans ?_ (hsum (A c z))
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [v,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,ha.2.1,hsemiA.symm (e i) w,
      hsemiA.skew (e i) w,ha',hb']
    ring
  have ht := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => line_square hsemi (e i) (a i) (b i) w d)
  change ∑ i, 2*d*B c z (v i) (Complex.I • w) ≤
    ∑ i, ((a i^2+b i^2)*B c z w (Complex.I • w) + d^2*B c z (e i) (Complex.I • e i)) at ht
  rw [← Finset.mul_sum,hsum,Finset.sum_add_distrib,← Finset.sum_mul,hd',← Finset.mul_sum] at ht
  rw [traceA,contraction_formula hA c hz _ hb.1 he]
  apply le_of_mul_le_mul_left _ hd
  change d * _ ≤ d * ((∑ i, B c z (e i) (Complex.I • e i)) * d)
  linarith only [ht]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
