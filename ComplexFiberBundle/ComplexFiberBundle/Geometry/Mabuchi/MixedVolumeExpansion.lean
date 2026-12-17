import ComplexFiberBundle.Geometry.Mabuchi.RoofWeight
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
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection OrbitMinimum
open GeodesicTrace VolumeComparison MongeAmpere Aubin KahlerVolumeOrientation

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {A B : Forms n Y}


open private volumeLine volumeLine_eval volumeLine_degree from ComplexFiberBundle.Geometry.Mabuchi.RoofInterpolation
open Polynomial

/-- We can recover the variation of the volume form from its values at
the integers between zero and the complex dimension. -/
theorem volume_interpolation (n : ℕ) :
    ∃ w : Fin (n+1) → ℝ, ∀ (P H : Bilinear n),
      fderiv ℝ volumeCoefficient P H =
        ∑ i, w i * volumeCoefficient (P + (i.val : ℝ) • H) := by
  let v : Fin (n+1) → ℝ := fun i => i.val
  have hi : Function.Injective v := by
    intro i j h
    apply Fin.ext
    exact_mod_cast (show (i.val : ℝ) = j.val from h)
  let L := Lagrange.basis Finset.univ v
  refine ⟨fun i => (L i).derivative.eval 0,fun P H => ?_⟩
  have hdeg : (volumeLine P H).degree < (Finset.univ : Finset (Fin (n+1))).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree
      (by exact_mod_cast Nat.lt_succ_of_le (volumeLine_degree P H))
  have he := Lagrange.eq_interpolate (f := volumeLine P H) (s := Finset.univ) hi.injOn hdeg
  have hp := (volumeLine P H).hasDerivAt 0
  simp_rw [volumeLine_eval] at hp
  rw [(volume_line_deriv P H).unique hp]
  conv_lhs => rw [he]
  simp only [Lagrange.interpolate_apply,derivative_sum,derivative_C_mul,eval_finsetSum,
    eval_mul,eval_C,volumeLine_eval,L,v]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem kahler_add_nat (hA : Kahler A) (hB : Kahler B) (m : ℕ) :
    Kahler (A + (m : ℝ) • B) := by
  induction m with
  | zero =>
    have hh : A + ((0 : ℕ) : ℝ) • B = A := by
      funext c z
      ext x y
      change A c z x y + ((0 : ℕ) : ℝ) * B c z x y = A c z x y
      simp
    rwa [hh]
  | succ m ih =>
    have hh : A + ((m+1 : ℕ) : ℝ) • B = (A + (m : ℝ) • B) + B := by
      funext c z
      ext x y
      change A c z x y + ((m + 1 : ℕ) : ℝ) * B c z x y =
        A c z x y + (m : ℝ) * B c z x y + B c z x y
      rw [Nat.cast_add,Nat.cast_one]
      ring
    rw [hh]
    exact kahler_sum_forms ih hB

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- The mixed measure tested against a continuous function is a fixed
linear combination of ordinary volumes of sums of positive forms. -/
theorem mixed_volume_expansion (n : ℕ) {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] [BorelSpace Y]
    [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] :
    ∃ w : Fin (n+1) → ℝ, ∀ {A B : Forms n Y}, Kahler A → Kahler B →
      ∀ {f : Y → ℝ}, Continuous f →
        (∫ y, f y * Delta.trace A B y ∂kahlerVolume A) =
          ∑ i, w i * (∫ y, f y ∂kahlerVolume (A + (i.val : ℝ) • B)) := by
  obtain ⟨w,hw⟩ := volume_interpolation n
  refine ⟨w,?_⟩
  intro A B hA hB f hf
  let S := fun i : Fin (n+1) => A + (i.val : ℝ) • B
  have hs (i : Fin (n+1)) : Kahler (S i) := kahler_add_nat hA hB i.val
  have hlin (y : Y) : Delta.trace A B y = ∑ i, w i * volumeRatio A (S i) y := by
    obtain ⟨c,x,hx,rfl⟩ := Orbit.covered (n := n) y
    let z := realAxes n x
    have hz : z ∈ c.dom := hx
    change Delta.trace A B (c.param z) = ∑ i, w i * volumeRatio A (S i) (c.param z)
    rw [Delta.trace_chart hA hB c hz]
    obtain ⟨ha,hJ,hp,_⟩ := (hA.1 c).2.2 z hz
    apply mul_right_cancel₀ (positiveVolumeCoefficient _ ha hJ hp).ne'
    rw [← volume_trace hA c hz _ ((hB.1 c).2.2 z hz).1,hw,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [volumeRatio_chart hA (hs i) c hz,mul_assoc,
      div_mul_cancel₀ _ (positiveVolumeCoefficient _ ha hJ hp).ne']
    rfl
  let g := fun (i : Fin (n+1)) (y : Y) => w i * (volumeRatio A (S i) y * f y)
  have hr (i : Fin (n+1)) := (volumeRatio_spec hA (hs i)).2.2
  have hint (i : Fin (n+1)) : Integrable (g i) (kahlerVolume A) := by
    rw [← dV_eq_kahlerVolume hA,← volumeOf_eq_dV hA]
    let _ := Orbit.volume_finite hA
    have hc : Continuous (g i) := continuous_const.mul ((hr i).1.mul hf)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (y : Y) : f y * Delta.trace A B y = ∑ i, g i y := by
    rw [hlin,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold g
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hint i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∫ y, w i * (volumeRatio A (S i) y * f y) ∂kahlerVolume A) =
    w i * (∫ y, f y ∂kahlerVolume (S i))
  rw [integral_const_mul,(hr i).2 f hf]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
