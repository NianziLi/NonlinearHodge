import ComplexFiberBundle.Geometry.Mabuchi.PotentialOscillation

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

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
    [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
    {Ω A : Forms n Y}

open PotentialEstimate

variable [ConnectedSpace Y]

/-- In the volume of the reference form, both the energy and squared
deviation of any smooth Kähler potential are controlled by its oscillation.
In particular both estimates are invariant under adding a constant. -/
theorem potential_variance (hΩ : Kahler Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Y → ℝ, SmoothPotential (n := n) u →
      ∀ A : Forms n Y, Kahler A →
        (∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b) →
      let osc := sSup (range u) - sInf (range u)
      (∫ y, poissonMetric Ω (poissonGradientIn Ω u) (poissonGradientIn Ω u) y ∂dV Ω) / 2 ≤
          n * (dV Ω).real univ * osc ∧
        (∫ y, (u y - (∫ z, u z ∂dV Ω) / (dV Ω).real univ)^2 ∂dV Ω) ≤ C * osc := by
  obtain ⟨C,hC,est⟩ := potential_oscillation hΩ
  refine ⟨C,hC,?_⟩
  intro u hu A hA he
  let a := sInf (range u)
  let b := sSup (range u)
  have hb : IsCompact (range u) := isCompact_range hu.1
  have hl (y : Y) : a ≤ u y ∧ u y ≤ b :=
    ⟨csInf_le hb.bddBelow (mem_range_self y),le_csSup hb.bddAbove (mem_range_self y)⟩
  have hab : a ≤ b := (hl (Classical.arbitrary Y)).1.trans (hl (Classical.arbitrary Y)).2
  constructor
  · have hd := dirichlet_oscillation hΩ hA hu he a b 0 hab hl
    simpa only [sub_zero] using hd
  let v := fun y => u y - a
  have hev (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (p q : Coord n) :
      A c z p q = Ω c z p q + ddc v c z p q := by
    have hg : fderiv ℝ (v ∘ c.param) =ᶠ[𝓝 z] fderiv ℝ (u ∘ c.param) := by
      filter_upwards [c.openDom.mem_nhds hz] with w hw
      exact shift_deriv hu a c hw
    rw [he c z hz]
    unfold ddc
    rw [hg.fderiv_eq]
  have hv (y : Y) : |v y| ≤ b - a := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hl y).1 : 0 ≤ v y)]
    exact sub_le_sub (hl y).2 le_rfl
  have ht := est v (shift_smooth hu a) A hA hev (b - a) hv
  have hV : (dV Ω).real univ ≠ 0 := by
    rw [dV_eq_kahlerVolume hΩ]
    let : IsFiniteMeasure (kahlerVolume Ω) := volume_finite hΩ
    exact (ENNReal.toReal_pos (volume_pos hΩ MeasurableSet.univ
      (x := Classical.arbitrary Y) univ_mem).ne' (measure_ne_top _ _)).ne'
  have hs (y : Y) :
      u y - (∫ z, u z ∂dV Ω) / (dV Ω).real univ =
      v y - (∫ z, v z ∂dV Ω) / (dV Ω).real univ := by
    let : IsFiniteMeasure (dV Ω) := by rw [dV_eq_kahlerVolume hΩ]; exact volume_finite hΩ
    unfold v
    rw [integral_sub (continuous_integrable hΩ hu.1) (integrable_const a),
      integral_const,smul_eq_mul,sub_div,mul_div_cancel_left₀ _ hV]
    ring
  refine le_trans (le_of_eq (integral_congr_ae ?_)) ht
  exact ae_of_all _ fun y => congrArg (fun t : ℝ => t ^ 2) (hs y)

end ComplexFiberBundle.Geometry.Mabuchi
end
