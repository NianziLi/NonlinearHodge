import ComplexFiberBundle.Geometry.Mabuchi.AngularMaximum

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}


open Metric Real

variable {x d : SpaceTime n} {c : Patch n Y} {f g B U : SpaceTime n → ℝ}
    {a b K p M : ℝ} {ℓ : StripTangent n →L[ℝ] ℂ}

theorem shiftedTrial_levi
    (hf : ContDiffAt ℝ ∞ f (x+d)) (hg : ContDiffAt ℝ ∞ g (x-d))
    (hm : Mixed Ω c f (x+d)) (hn : Mixed Ω c g (x-d))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (r s : ℝ) (w : Coord n)
    (hl : ℓ ((s,Complex.I • w),r) = Complex.I * ℓ ((r,w),-s)) :
    let k := ℓ ((r,w),-s) • d.2
    let T := fderiv ℝ (fderiv ℝ (shiftedTrial a b f g x d ℓ)) (x,0)
    0 ≤ 2*a*Ω c (x.2+d.2) (w+k) (Complex.I • (w+k)) +
      2*b*Ω c (x.2-d.2) (w-k) (Complex.I • (w-k)) +
      T ((r,w),-s) ((r,w),-s) + T ((s,Complex.I • w),r) ((s,Complex.I • w),r) := by
  intro k T
  let u : StripTangent n := ((r,w),-s)
  let v : StripTangent n := ((s,Complex.I • w),r)
  have hu : (plusDirection d ℓ u).2 = w+k := rfl
  have hu' : (minusDirection d ℓ u).2 = w-k := rfl
  have hv : (plusDirection d ℓ v).2 = Complex.I • (w+k) := by
    change Complex.I • w + ℓ ((s,Complex.I • w),r) • d.2 = _
    rw [hl,mul_smul,smul_add]
  have hv' : (minusDirection d ℓ v).2 = Complex.I • (w-k) := by
    change Complex.I • w - ℓ ((s,Complex.I • w),r) • d.2 = _
    rw [hl,mul_smul,smul_sub]
  have hp := hm (plusDirection d ℓ u).1 (plusDirection d ℓ v).1 (w+k)
  have hq := hn (minusDirection d ℓ u).1 (minusDirection d ℓ v).1 (w-k)
  have hu₀ : ((plusDirection d ℓ u).1,w+k) = plusDirection d ℓ u :=
    Prod.ext rfl hu.symm
  have hu₁ : ((minusDirection d ℓ u).1,w-k) = minusDirection d ℓ u :=
    Prod.ext rfl hu'.symm
  have hv₀ : ((plusDirection d ℓ v).1,Complex.I • (w+k)) = plusDirection d ℓ v :=
    Prod.ext rfl hv.symm
  have hv₁ : ((minusDirection d ℓ v).1,Complex.I • (w-k)) = minusDirection d ℓ v :=
    Prod.ext rfl hv'.symm
  rw [hu₀,hv₀,Prod.snd_add] at hp
  rw [hu₁,hv₁,Prod.snd_sub] at hq
  change 0 ≤ _ + T u u + T v v
  unfold T
  rw [shiftedTrial_hessian hf hg,shiftedTrial_hessian hf hg]
  linarith only [mul_nonneg ha hp,mul_nonneg hb hq]

/-- Local criterion ruling out an interior positive maximum after a
holomorphic variation of the displacement. -/
theorem strip_shift_test
    (hp : 0 < p) (hK : 0 < K)
    (hf : ContDiffAt ℝ ∞ f (x+d)) (hg : ContDiffAt ℝ ∞ g (x-d))
    (hf' : Mixed Ω c f (x+d)) (hg' : Mixed Ω c g (x-d))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB : ContDiffAt ℝ ∞ B x)
    (hbnd : ∀ (r s : ℝ) (w : Coord n),
      fderiv ℝ (fderiv ℝ B) x (r,w) (r,w) +
        fderiv ℝ (fderiv ℝ B) x (s,Complex.I • w) (s,Complex.I • w) ≤
        M*‖w‖^2 - 2*(r^2+s^2))
    (hm : IsLocalMax (weightedSpin a b K p f g B U d) (x,0))
    (hs : ∀ r s : ℝ, ∀ w : Coord n, (r ≠ 0 ∨ s ≠ 0 ∨ w ≠ 0) →
      let P := exp (B x + K * weightRoot K (exp (B x)) (pairedValue a b f g x d))
      let L := variationAxis K P p (slopePair a b f g x d) (fderiv ℝ B x)
      let k := L ((r,w),-s) • d.2
      2*a*Ω c (x.2+d.2) (w+k) (Complex.I • (w+k)) +
        2*b*Ω c (x.2-d.2) (w-k) (Complex.I • (w-k)) +
        P*(M*‖w‖^2 - 2*(r^2+s^2)) < 2*(1+K*P)*Ω c x.2 w (Complex.I • w)) :
    ∃ G : SpaceTime n → ℝ, ContDiffAt ℝ ∞ G x ∧ IsLocalMax (G-U) x ∧ StrictMixed Ω c G x := by
  apply phase_test hp hK hf hg hB hm
  intro r s w hw P L T H
  have hd := shiftedTrial_levi (ℓ := L) hf hg hf' hg' ha hb r s w (axisLinear_complex _ _ _ _)
  have he := hs r s w hw
  let k := L ((r,w),-s) • d.2
  change 0 ≤ 2*a*Ω c (x.2+d.2) (w+k) (Complex.I • (w+k)) +
      2*b*Ω c (x.2-d.2) (w-k) (Complex.I • (w-k)) +
      T ((r,w),-s) ((r,w),-s) + T ((s,Complex.I • w),r) ((s,Complex.I • w),r) at hd
  change 2*a*Ω c (x.2+d.2) (w+k) (Complex.I • (w+k)) +
        2*b*Ω c (x.2-d.2) (w-k) (Complex.I • (w-k)) +
        P*(M*‖w‖^2 - 2*(r^2+s^2)) < 2*(1+K*P)*Ω c x.2 w (Complex.I • w) at he
  have h0 : 0 < P := exp_pos _
  have h1 := mul_le_mul_of_nonneg_left (hbnd r s w) h0.le
  unfold H
  linarith only [hd,he,h1]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
