import Mathlib

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- A test with two endpoint layers. Its derivative is the difference
of nonnegative weights with the same strictly positive integral. -/
structure EndCut (δ : ℝ) where
  χ : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  smooth : ContDiff ℝ ∞ χ
  su : ContDiff ℝ ∞ u
  sv : ContDiff ℝ ∞ v
  left : χ 0 = 0
  right : χ 1 = 0
  nonneg : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ χ t
  slope : deriv χ = fun t => u t - v t
  u₀ : u 0 = 1
  v₁ : v 1 = 1
  u₁ : u 1 = 0
  v₀ : v 0 = 0
  nu : ∀ t, 0 ≤ u t
  nv : ∀ t, 0 ≤ v t
  du : ∀ t, deriv u t ≤ 0
  dv : ∀ t, 0 ≤ deriv v t
  farLeft : ∀ t, δ ≤ t → u t = 0
  farRight : ∀ t, δ ≤ 1-t → v t = 0
  weight : (∫ t in (0:ℝ)..1, v t) = ∫ t in (0:ℝ)..1, u t
  positive : 0 < ∫ t in (0:ℝ)..1, u t

theorem endCut_exists {δ : ℝ} (hδ : 0 < δ) (h₁ : δ ≤ 1) : Nonempty (EndCut δ) := by
  let u : ℝ → ℝ := fun t => Real.smoothTransition ((δ - t) / δ)
  let v : ℝ → ℝ := fun t => u (1 - t)
  have hu : ContDiff ℝ ∞ u := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const δ)
  have hv : ContDiff ℝ ∞ v := hu.comp (contDiff_const.sub contDiff_id)
  have hf : Antitone u := fun a b h =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_left h δ) hδ.le)
  have hg : Monotone v := fun a b h => hf (sub_le_sub_left h 1)
  have hu₀ : u 0 = 1 := by simp [u,div_self hδ.ne']
  have hu' (t : ℝ) (ht : δ ≤ t) : u t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ht) hδ.le)
  have he : (∫ t in (0:ℝ)..1, v t) = ∫ t in (0:ℝ)..1, u t := by
    unfold v
    rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
  let w : ℝ → ℝ := fun t => u t - v t
  let χ : ℝ → ℝ := fun s => ∫ t in (0:ℝ)..s, w t
  have hw : Continuous w := hu.continuous.sub hv.continuous
  have hd (s : ℝ) : HasDerivAt χ (w s) s :=
    intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _)
      (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
  have hχ : deriv χ = w := funext fun s => (hd s).deriv
  have hs : ContDiff ℝ ∞ χ := contDiff_infty_iff_deriv.mpr
    ⟨fun s => (hd s).differentiableAt,by rw [hχ]; exact hu.sub hv⟩
  have he₁ : χ 1 = 0 := by
    unfold χ w
    rw [intervalIntegral.integral_sub (hu.continuous.intervalIntegrable _ _)
      (hv.continuous.intervalIntegrable _ _),he,sub_self]
  have hχ₀ (t) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ χ t := by
    rcases le_total t (1-t) with h|h
    · apply intervalIntegral.integral_nonneg ht.1
      intro s hs'
      exact sub_nonneg.mpr (hf (show s ≤ 1-s by linarith [hs'.2]))
    · have hsum : χ t + (∫ s in t..1, w s) = 0 :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hw.intervalIntegrable _ _) (hw.intervalIntegrable _ _)).trans he₁
      have hh : 0 ≤ ∫ s in t..1, -w s := by
        apply intervalIntegral.integral_nonneg ht.2
        intro s hs'
        exact neg_nonneg.mpr (sub_nonpos.mpr (hf (show 1-s ≤ s by linarith [hs'.1])))
      rw [intervalIntegral.integral_neg] at hh
      linarith
  have hn (t) : 0 ≤ u t := Real.smoothTransition.nonneg _
  exact ⟨⟨χ,u,v,hs,hu,hv,by simp [χ],he₁,hχ₀,hχ,hu₀,by simpa [v] using hu₀,
    hu' 1 h₁,by simpa [v] using hu' 1 h₁,hn,fun t => hn (1-t),fun _ => hf.deriv_nonpos,
    fun _ => hg.deriv_nonneg,hu',fun t => hu' (1-t),he,
    intervalIntegral.integral_pos zero_lt_one hu.continuous.continuousOn (fun t _ => hn t)
      ⟨0,⟨le_rfl,zero_le_one⟩,by rw [hu₀]; exact zero_lt_one⟩⟩⟩

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
