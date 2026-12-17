import ComplexFiberBundle.Geometry.Mabuchi.StripApproximationData
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKRealCoordinates

noncomputable section
open Filter Set
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

/-- Good points for the volume asymptotic include both smooth end slices.
In the interior the differentiability assumption concerns all variables. -/
def goodPoint (φ : StripPoint n → ℝ) (p : StripPoint n) : Prop :=
  endTime p.1 ∨ DifferentiableAt ℝ (fderiv ℝ φ) p

/-- Local plurisubharmonic weights for the logarithmic volume, tested on
a fixed closed spatial ball. The exhaustion parameter R is held fixed
in the first asymptotic. -/
structure KernelData (φ : StripPoint n → ℝ) (K : Set (Coord n)) where
  B : ℕ → ℕ → StripPoint n → ℝ
  J : ℕ → StripPoint n → ℝ
  M : ℝ
  smooth : ∀ R : ℕ, 1 ≤ R → ∀ᶠ N : ℕ in atTop,
    ∀ ε : ℝ, 0 < ε → ∃ H : StripPoint n → ℝ,
      ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K, ContDiffAt ℝ ∞ H p ∧
        |H p - B R N p| ≤ ε ∧ ∀ a b w, 0 ≤ mixedValue 0 H p a b w
  upper : ∀ R : ℕ, 1 ≤ R → ∀ᶠ N : ℕ in atTop,
    ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K, B R N p - (N:ℝ)^2 * φ p ≤ M
  inner : ∀ R : ℕ, 1 ≤ R → ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K, goodPoint φ p →
    Tendsto (fun N : ℕ => Real.exp (B R N p - (N:ℝ)^2 * φ p)) atTop (𝓝 (J R p))
  outer : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K, goodPoint φ p →
    Tendsto (fun R => J R p) atTop
      (𝓝 (symplecticDensity (curv (fun z => φ (p.1,z)) p.2)))

/-- The logarithmic weights may be replaced, independently at each
scale, by smooth plurisubharmonic approximants with a vanishing error.
The positive truncation on the exponential scale also covers points
where the limiting density vanishes. -/
theorem truncated_limits_of_tendsto (P d : ℝ) (B : ℕ → ℕ → ℝ) (J : ℕ → ℝ)
    (hi : ∀ R : ℕ, 1 ≤ R →
      Tendsto (fun N : ℕ => Real.exp (B R N - (N:ℝ)^2 * P)) atTop (𝓝 (J R)))
    (ho : Tendsto J atTop (𝓝 d))
    (A C ℓ ψ : ℝ) (F v : ℕ → ℝ) (G : ℕ → ℕ → ℝ)
    (hv : Tendsto v atTop (𝓝 (P - ψ)))
    (hF : Tendsto (fun j => Real.exp (F j + ℓ)) atTop (𝓝 d))
    (hG : ∀ R : ℕ, 1 ≤ R → ∀ᶠ N : ℕ in atTop,
      |G R N - B R N| ≤ ((N:ℝ) + 1)⁻¹) :
    ∃ (u : ℝ) (h : ℕ → ℝ) (b : ℕ → ℕ → ℝ),
      Tendsto (fun j => max (F j) (-A - C * v j) + ℓ) atTop (𝓝 u) ∧
      Tendsto h atTop (𝓝 u) ∧
      (∀ R, 1 ≤ R → Tendsto (b R) atTop (𝓝 (h R))) ∧
      (∀ R, 1 ≤ R → ∀ N : ℕ, 1 ≤ N →
        Tendsto (fun j => max (G R N - (N:ℝ)^2 * (v j + ψ)) (-A - C * v j + ℓ))
          atTop (𝓝 (b R N))) := by
  let V := P - ψ
  let floor := fun v : ℝ => -A - C * v + ℓ
  let cut := fun a v : ℝ => Real.log (max a (Real.exp (floor v)))
  have cut_eq (x v : ℝ) : cut (Real.exp x) v = max x (floor v) := by
    unfold cut
    rw [← Real.exp_monotone.map_max,Real.log_exp]
  have hc {a : ℝ} : ContinuousAt (fun q : ℝ × ℝ => cut q.1 q.2) (a,V) := by
    have h : 0 < max a (Real.exp (floor V)) :=
      (Real.exp_pos _).trans_le (le_max_right _ _)
    unfold cut
    have h₁ : ContinuousAt (fun q : ℝ × ℝ => max q.1 (Real.exp (floor q.2))) (a,V) := by
      unfold floor
      fun_prop
    exact h₁.log (ne_of_gt h)
  let W := d
  refine ⟨cut W V,fun R => cut (J R) V,
    fun R N => max (G R N - (N:ℝ)^2 * P) (floor V),?_,?_,?_,?_⟩
  · apply ((hc (a := W)).tendsto.comp (hF.prodMk_nhds hv)).congr'
    filter_upwards with j
    change cut (Real.exp (F j + ℓ)) (v j) = _
    rw [cut_eq]
    exact max_add_add_right _ _ _
  · have h : 0 < max W (Real.exp (floor V)) := (Real.exp_pos _).trans_le (le_max_right _ _)
    exact (ho.max (tendsto_const_nhds (x := Real.exp (floor V)))).log h.ne'
  · intro R hR
    have he : Tendsto (fun N : ℕ => G R N - B R N) atTop (𝓝 0) := by
      have hi : Tendsto (fun N : ℕ => ((N:ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        by
          have h₁ : Tendsto (fun N : ℕ => 1 / ((N:ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa only [one_div] using h₁
      exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hG R hR) hi
    have hi := (hi R hR).mul he.rexp
    rw [Real.exp_zero,mul_one] at hi
    have hh : 0 < max (J R) (Real.exp (floor V)) :=
      (Real.exp_pos _).trans_le (le_max_right _ _)
    apply ((hi.max (tendsto_const_nhds (x := Real.exp (floor V)))).log hh.ne').congr'
    filter_upwards with N
    change cut (Real.exp _ * Real.exp _) V = _
    rw [← Real.exp_add,cut_eq]
    congr 1
    ring
  · intro R _ N _
    have h₁ := (tendsto_const_nhds (x := G R N)).sub
      ((tendsto_const_nhds (x := (N:ℝ)^2)).mul (hv.add_const ψ))
    rw [sub_add_cancel] at h₁
    exact h₁.max (((tendsto_const_nhds (x := -A)).sub
      ((tendsto_const_nhds (x := C)).mul hv)).add_const ℓ)

theorem truncated_limits {φ : StripPoint n → ℝ} {K : Set (Coord n)}
    (D : KernelData φ K) {p : StripPoint n} (hp : p ∈ Icc (0:ℝ) 1 ×ˢ K)
    (hg : goodPoint φ p) (A C ℓ ψ : ℝ) (F v : ℕ → ℝ) (G : ℕ → ℕ → ℝ)
    (hv : Tendsto v atTop (𝓝 (φ p - ψ)))
    (hF : Tendsto (fun j => Real.exp (F j + ℓ)) atTop
      (𝓝 (symplecticDensity (curv (fun z => φ (p.1,z)) p.2))))
    (hG : ∀ R : ℕ, 1 ≤ R → ∀ᶠ N : ℕ in atTop,
      |G R N - D.B R N p| ≤ ((N:ℝ) + 1)⁻¹) :
    ∃ (u : ℝ) (h : ℕ → ℝ) (b : ℕ → ℕ → ℝ),
      Tendsto (fun j => max (F j) (-A - C * v j) + ℓ) atTop (𝓝 u) ∧
      Tendsto h atTop (𝓝 u) ∧
      (∀ R, 1 ≤ R → Tendsto (b R) atTop (𝓝 (h R))) ∧
      (∀ R, 1 ≤ R → ∀ N : ℕ, 1 ≤ N →
        Tendsto (fun j => max (G R N - (N:ℝ)^2 * (v j + ψ)) (-A - C * v j + ℓ))
          atTop (𝓝 (b R N))) := by
  exact truncated_limits_of_tendsto (φ p) _ (fun R N => D.B R N p) (fun R => D.J R p)
    (fun R hR => D.inner R hR p hp hg) (D.outer p hp hg) A C ℓ ψ F v G hv hF hG

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
