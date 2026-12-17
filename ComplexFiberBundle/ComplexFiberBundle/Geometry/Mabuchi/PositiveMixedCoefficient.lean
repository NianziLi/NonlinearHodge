import ComplexFiberBundle.Geometry.Mabuchi.RoofDensity
import ComplexFiberBundle.Geometry.Mabuchi.RoofInterpolation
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
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeOrientation
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection OrbitMinimum

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {A B : Forms n Y}


open private pairedRow pairedMatrix pairedNonnegative rowDet expandProduct from
  ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeOrientation
open private RoofSemi.paired_expansion from ComplexFiberBundle.Geometry.Mabuchi.RoofDensity

/-- The mixed expansion is grouped according to the number of rows drawn
from the second Gram system. The resulting determinants are nonnegative. -/
private theorem weighted_pairs {ι : Type*} [Fintype ι] {C : Bilinear n}
    (W : ι → AxisIndex n → ℝ) (k : ι → ℕ) (s : ℝ)
    (h : ∀ p q, C (axis p) (axis q) =
      ∑ j, s ^ k j * (W j p * pairedRow (W j) q)) :
    volumeCoefficient C =
      (∑ g : Fin n → ι, s ^ (∑ i, k (g i)) * (pairedMatrix (W ∘ g)).det) /
        ((2 : ℝ)^n * (n.factorial : ℝ)) := by
  classical
  have hd (g : Fin n → ι) :
      (pairedMatrix (W ∘ g)).det =
        ∑ σ : Equiv.Perm (AxisIndex n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin n, W (g i) (σ (i,false)) * pairedRow (W (g i)) (σ (i,true)) := by
    rw [rowDet]
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine congrArg (fun a : ℝ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * a) ?_
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [pairedMatrix,mul_comm]
  unfold volumeCoefficient
  simp_rw [h,expandProduct,Finset.mul_sum,hd]
  conv_lhs => rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  ring

private theorem derivative_coefficient_le (m : ℕ) :
    (m : ℝ) * 0 ^ (m - 1) ≤ 1 := by
  rcases m with _|m
  · simp
  rcases m with _|m
  · simp
  simp

/-- In the positive cone, the first mixed coefficient at zero is at most
the volume of the sum. -/
theorem cofactor_le_sum_volume {C D : Bilinear n} (hC : RoofSemi C) (hD : RoofSemi D) :
    fderiv ℝ volumeCoefficient C D ≤ volumeCoefficient (C + D) := by
  classical
  obtain ⟨V,hv⟩ := RoofSemi.paired_expansion hC
  obtain ⟨T,ht⟩ := RoofSemi.paired_expansion hD
  let ι := AxisIndex n ⊕ AxisIndex n
  let W : ι → AxisIndex n → ℝ := Sum.elim V T
  let k : ι → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  let m := fun g : Fin n → ι => ∑ i, k (g i)
  let b := fun g : Fin n → ι => (pairedMatrix (W ∘ g)).det
  let d := (2 : ℝ)^n * (n.factorial : ℝ)
  have he (s : ℝ) : volumeCoefficient (C + s • D) =
      (∑ g, s ^ m g * b g) / d := by
    apply weighted_pairs W k s
    intro p q
    rw [Fintype.sum_sum_type]
    change C (axis p) (axis q) + s * D (axis p) (axis q) =
      (∑ j, s^0 * (V j p * pairedRow (V j) q)) +
        ∑ j, s^1 * (T j p * pairedRow (T j) q)
    simp only [pow_zero,one_mul,pow_one,← Finset.mul_sum,hv p q,ht p q]
  have hd : HasDerivAt (fun t : ℝ => (∑ g, t ^ m g * b g) / d)
      ((∑ g, ((m g : ℝ) * 0 ^ (m g - 1)) * b g) / d) 0 :=
    (HasDerivAt.fun_sum fun g _ => (hasDerivAt_pow (m g) (0 : ℝ)).mul_const (b g)).div_const d
  have h₀ := volume_line_deriv C D
  simp_rw [he] at h₀
  have h₁ := he 1
  rw [one_smul] at h₁
  rw [h₀.unique hd,h₁]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun g _ => ?_) (by unfold d; positivity)
  rw [one_pow]
  exact mul_le_mul_of_nonneg_right (derivative_coefficient_le _) (pairedNonnegative (W ∘ g))

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
