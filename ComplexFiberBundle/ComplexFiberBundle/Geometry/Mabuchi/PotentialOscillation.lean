import ComplexFiberBundle.Geometry.Mabuchi.PotentialVolume

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeOrientation
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
namespace ComplexFiberBundle.Geometry.Mabuchi

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {n : ℕ}

open private gradPair from ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeLieDerivative
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
    [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω A : Forms n Y}

namespace PotentialEstimate

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma shift_smooth {u : Y → ℝ} (hu : SmoothPotential (n := n) u) (a : ℝ) :
    SmoothPotential (n := n) (fun y => u y - a) :=
  ⟨hu.1.sub continuous_const,fun c => (hu.2 c).sub contDiffOn_const⟩

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma shift_scalar {u : Y → ℝ} (hu : SmoothPotential (n := n) u) (a : ℝ) :
    (fun y => u y - a) ∈ smoothPoissonScalars n Y :=
  ⟨(shift_smooth hu a).1,fun c _ hz =>
    ((shift_smooth hu a).2 c).contDiffAt (c.openDom.mem_nhds hz)⟩

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
lemma shift_deriv {u : Y → ℝ} (hu : SmoothPotential (n := n) u) (a : ℝ)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    fderiv ℝ ((fun y => u y - a) ∘ c.param) z = fderiv ℝ (u ∘ c.param) z :=
  ((((hu.2 c).contDiffAt (c.openDom.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt.sub_const a).fderiv

theorem action_poisson (hΩ : Kahler Ω) {u : Y → ℝ}
    (hu : SmoothPotential (n := n) u) (a b : ℝ) (y : Y) :
    gradientAction Ω u (fun x => u x - a) y =
    poissonMetric Ω (poissonGradientIn Ω (fun x => u x - b))
      (poissonGradientIn Ω (fun x => u x - b)) y := by
  let c := selectedChart n y
  let z := reader c y
  have hy : y ∈ chartSet c := selected_mem y
  have hz : z ∈ c.dom := (readSpec c hy).1
  have hp := ((hΩ.1 c).2.2 z hz).2.2.1
  have hw := poissonGradient_fieldLaw hΩ (shift_scalar hu b)
  let W := poissonGradientIn Ω (fun x => u x - b)
  have hloc : poissonMetric Ω W W y = Ω c z (W c z) (Complex.I • W c z) :=
    ((congrArg (poissonMetric Ω W W) (readSpec c hy).2.1).symm).trans
      (poissonMetric_in_patch hΩ hw hw c z hz)
  have hg : Ω c z (W c z) = Ω c z (field Ω u c z) := by
    apply ContinuousLinearMap.ext
    intro v
    let w := -(Complex.I • v)
    have he : Complex.I • w = v := by
      simp [w,smul_smul,Complex.I_mul_I]
    have h₁ := (kahlerGradientIn_spec hp
      (fderiv ℝ ((fun x => u x - b) ∘ c.param) z)).2 w
    have h₂ := DFunLike.congr_fun (gradPair (Ω c) (u ∘ c.param) hp) w
    change Ω c z (W c z) (Complex.I • w) =
      fderiv ℝ ((fun x => u x - b) ∘ c.param) z w at h₁
    rw [shift_deriv hu b c hz, he] at h₁
    rw [metricOf_apply,he] at h₂
    exact h₁.trans h₂.symm
  have hW : W c z = field Ω u c z := pairInjective hp hg
  rw [hloc,hW]
  change fderiv ℝ ((fun x => u x - a) ∘ c.param) z (field Ω u c z) = _
  rw [shift_deriv hu a c hz]
  exact (DFunLike.congr_fun (gradPair (Ω c) (u ∘ c.param) hp) (field Ω u c z)).symm

variable [CompactSpace Y] [T2Space Y]

/-- A scalar potential in the convention i∂∂̄u = ddᶜu of PotentialClass.
The real Laplacian is twice the complex trace. -/
theorem laplacian_lower (hΩ : Kahler Ω) (hA : Kahler A) {u : Y → ℝ}
    (hu : SmoothPotential (n := n) u)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b)
    (y : Y) : -(2 * (n : ℝ)) ≤ linearize Ω Ω u y := by
  obtain ⟨c,hc,hy⟩ := smoothPatchCover (n := n) y
  let z := reader c y
  have hz : z ∈ c.dom := (readSpec c hy).1
  have hs : c.param z = y := (readSpec c hy).2.1
  have h := (hΩ.1 c).2.2 z hz
  have h' := (hA.1 c).2.2 z hz
  obtain ⟨L,hL⟩ := liftTangent h.2.2.1 (A c z - Ω c z)
  let P := L.toContinuousLinearMap
  have law (a b : Coord n) : Ω c z (P a) b = A c z a b - Ω c z a b := hL a b
  have hf : firstFrame (Ω c z) P = delta (u ∘ c.param) z := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    rw [firstFrame_apply,skewOfAlt h.1 a (P b),law,law,
      skewOfAlt h'.1 b a,skewOfAlt h.1 b a,he c z hz,delta_apply]
    unfold ddc
    ring
  have hp : 0 < volumeCoefficient (Ω c z) := positiveVolumeCoefficient _ h.1 h.2.1 h.2.2.1
  have hd := (affineLineD (Ω c z) (firstFrame (Ω c z) P) 0)
  have hv := ((coeffSmooth (Ω c z)).differentiableAt (by simp)).hasFDerivAt
  have ht : HasDerivAt (fun s : ℝ => volumeCoefficient (Ω c z + s • firstFrame (Ω c z) P))
      (fderiv ℝ volumeCoefficient (Ω c z) (firstFrame (Ω c z) P)) 0 := by
    apply curveCompD _ _ hd
    have h0 : Ω c z + (0:ℝ) • firstFrame (Ω c z) P = Ω c z := by
      apply ContinuousLinearMap.ext
      intro a
      apply ContinuousLinearMap.ext
      intro b
      change Ω c z a b + (0:ℝ) * firstFrame (Ω c z) P a b = _
      rw [zero_mul,add_zero]
    rw [h0]
    exact hv
  rw [dVolume_frame,hf] at ht
  have ht' := ht.div_const (volumeCoefficient (Ω c z))
  rw [mul_div_cancel_right₀ _ hp.ne'] at ht'
  have hid : linearize Ω Ω u y = frameTrace P := by
    refine (ratio_deriv hΩ hΩ hu y).unique (ht'.congr_of_eventuallyEq ?_)
    apply Eventually.of_forall
    intro t
    rw [← hs]
    exact ratio_in_chart hΩ hΩ hu c hc hz t
  obtain ⟨e,-,he'⟩ := smoothAdaptedChartFrame hΩ c
  rw [hid,frameTrace_eq]
  have htr := adaptedRealTrace h.1 h.2.1 (he' z hz) L
  apply le_trans _ htr.ge
  have hb (i : Fin n) : 0 ≤ A c z (e z i) (Complex.I • e z i) := by
    by_cases hi : e z i = 0
    · simp [hi]
    exact (h'.2.2.1 _ hi).le
  calc
    -(2 * (n : ℝ)) = ∑ _i : Fin n, (-2 : ℝ) := by simp; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      change -2 ≤ Ω c z (P (e z i)) (Complex.I • e z i) -
        Ω c z (P (Complex.I • e z i)) (e z i)
      rw [law,law,skewOfAlt h'.1 (Complex.I • e z i),skewOfAlt h.1 (Complex.I • e z i),
        (he' z hz).1,ite_eq_left rfl]
      linarith only [hb i]

end PotentialEstimate

variable [CompactSpace Y] [T2Space Y]

open PotentialEstimate

/-- The complex Dirichlet energy, one half of the real Dirichlet energy
for the fixed Riemannian metric, is bounded by n V (b − a) for a ≤ u ≤ b.
The centering constant in the gradient is arbitrary. -/
theorem dirichlet_oscillation (hΩ : Kahler Ω) (hA : Kahler A) {u : Y → ℝ}
    (hu : SmoothPotential (n := n) u)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b)
    (a b m : ℝ) (hab : a ≤ b) (h : ∀ y, a ≤ u y ∧ u y ≤ b) :
    (∫ y, poissonMetric Ω (poissonGradientIn Ω (fun x => u x - m))
      (poissonGradientIn Ω (fun x => u x - m)) y ∂dV Ω) / 2 ≤
      n * (dV Ω).real univ * (b - a) := by
  let : IsFiniteMeasure (dV Ω) := by rw [dV_eq_kahlerVolume hΩ]; exact volume_finite hΩ
  let k := 2 * (n : ℝ) * (b - a)
  have hk : 0 ≤ k := mul_nonneg (by positivity) (sub_nonneg.mpr hab)
  let F := fun y => (u y - a) * linearize Ω Ω u y
  have hlow (y : Y) : -k ≤ F y := by
    have h₁ := mul_le_mul_of_nonneg_left (laplacian_lower hΩ hA hu he y)
      (sub_nonneg.mpr (h y).1)
    have h₂ := mul_le_mul_of_nonneg_left (h y).2 (Nat.cast_nonneg (α := ℝ) n)
    dsimp only [F,k]
    linarith only [h₁,h₂]
  have hb : -k * (dV Ω).real univ ≤ ∫ y, F y ∂dV Ω := by
    by_cases hi : Integrable F (dV Ω)
    · have ht := integral_mono (integrable_const (-k)) hi hlow
      rw [integral_const,smul_eq_mul,mul_comm] at ht
      exact ht
    · rw [integral_undef hi]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) measureReal_nonneg
  have hi : (∫ y, F y ∂dV Ω) =
      -(∫ y, poissonMetric Ω (poissonGradientIn Ω (fun x => u x - m))
        (poissonGradientIn Ω (fun x => u x - m)) y ∂dV Ω) := by
    refine (green hΩ hΩ hu (shift_smooth hu a)).trans ?_
    rw [integral_neg]
    exact congrArg Neg.neg (integral_congr_ae (ae_of_all _ (action_poisson hΩ hu a m)))
  rw [hi] at hb
  unfold k at hb
  linarith only [hb]

variable [ConnectedSpace Y]

/-- Uniform linear control of the variance by the oscillation of potentials
in the Kähler class, with the measure of the original metric. -/
theorem potential_oscillation (hΩ : Kahler Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Y → ℝ, SmoothPotential (n := n) u →
      ∀ A : Forms n Y, Kahler A →
        (∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b) →
      ∀ R : ℝ, (∀ y, |u y| ≤ R) →
        (∫ y, (u y - (∫ z, u z ∂dV Ω) / (dV Ω).real univ)^2 ∂dV Ω) ≤ C * R := by
  obtain ⟨K,hK,hest⟩ := poissonGradientPoincare hΩ
  rw [← dV_eq_kahlerVolume hΩ] at hest
  let : IsFiniteMeasure (dV Ω) := by rw [dV_eq_kahlerVolume hΩ]; exact volume_finite hΩ
  let V := (dV Ω).real univ
  have hV : 0 < V := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    rw [dV_eq_kahlerVolume hΩ]
    exact (volume_pos hΩ MeasurableSet.univ (x := Classical.arbitrary Y) univ_mem).ne'
  refine ⟨4 * K * n * V + 1,by positivity,?_⟩
  intro u hu A hA he R hR
  have hr : 0 ≤ R := (abs_nonneg _).trans (hR (Classical.arbitrary Y))
  let m := (∫ z, u z ∂dV Ω) / V
  have hm : (∫ y, u y - m ∂dV Ω) = 0 := by
    rw [integral_sub (continuous_integrable hΩ hu.1) (integrable_const m),
      integral_const,smul_eq_mul]
    change (∫ y, u y ∂dV Ω) - V * ((∫ y, u y ∂dV Ω) / V) = 0
    rw [mul_div_cancel₀ _ hV.ne',sub_self]
  have ht := hest _ (shift_scalar hu m) hm
  refine ht.trans ?_
  have hd := dirichlet_oscillation hΩ hA hu he (-R) R m (by linarith)
    (fun y => abs_le.mp (hR y))
  have hn := mul_le_mul_of_nonneg_left hd hK.le
  unfold V
  linarith only [hn,hr]

end ComplexFiberBundle.Geometry.Mabuchi
end
