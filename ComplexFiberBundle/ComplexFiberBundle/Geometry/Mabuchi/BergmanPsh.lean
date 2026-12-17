import ComplexFiberBundle.Geometry.Mabuchi.BergmanCircleLower
import ComplexFiberBundle.Geometry.Mabuchi.BergmanCircleLevi
import ComplexFiberBundle.Geometry.Mabuchi.BergmanStripAxis

noncomputable section
open Filter Set Topology Metric MeasureTheory
open scoped ContDiff Convolution Real
open NzLean.HolomorphicConnections.FiberSmoothing
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
variable {n : ℕ}

variable {G : StripPoint n → ℝ} {K : Set (StripPoint n)}

/-- A single convolution radius suffices on the whole compact set.
Only the line disks used to verify the mixed Hessian inequality depend
on the direction. -/
theorem psh_smooth (hK : IsCompact K)
    (hG : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, ContinuousAt G q)
    (hs : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, ∀ (a b : ℝ) (w : Coord n), ∃ g : ℂ → ℝ,
      ContDiffAt ℝ 2 g 0 ∧ 0 ≤ leviT g 0 ∧ g 0 = G q ∧
        ∀ᶠ t in 𝓝 (0:ℂ), g t ≤ G (q.1+t.re*a+t.im*b,q.2+t • w))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H : StripPoint n → ℝ, ∀ p ∈ K, ContDiffAt ℝ ∞ H p ∧
      |H p - G p| ≤ ε ∧ ∀ a b w, 0 ≤ mixedValue 0 H p a b w := by
  let O := interior {q | ContinuousAt G q ∧ LineSupport G q}
  have hsub : K ⊆ O := by
    intro p hp
    exact mem_interior_iff_mem_nhds.mpr ((hG p hp).and (hs p hp))
  have hO (q : StripPoint n) (hq : q ∈ O) : ContinuousAt G q ∧ LineSupport G q :=
    interior_subset hq
  have hc : ContinuousOn G O := fun q hq => (hO q hq).1.continuousWithinAt
  let μ := (Measure.addHaar : Measure (StripPoint n))
  have : μ.IsAddHaarMeasure := by unfold μ; infer_instance
  obtain ⟨h,D,κ,F,hκ,hF,hb⟩ := kernel_local_approximation μ hK isOpen_interior hsub hc hε
  let H := S μ κ F
  have hH : ContDiff ℝ ∞ H := hκ.smooth_S hF
  refine ⟨H,?_⟩
  intro p hp
  obtain ⟨hap,hnear⟩ := hb p hp
  refine ⟨hH.contDiffAt,hap,?_⟩
  intro a b w
  let L := stripAxis a b w
  let A := fun z => H (p + L z)
  have hL : ContDiff ℝ ∞ (fun z => p + L z) := contDiff_const.add L.contDiff
  have hA : ContDiffAt ℝ 2 A 0 :=
    ((hH.comp hL).of_le (by simp)).contDiffAt
  have near (q : StripPoint n) (hq : q ∈ closedBall p (2*h)) :
      LineSupport G q ∧ F q = G q :=
    ⟨(hO q (hnear q hq).1).2,(hnear q hq).2⟩
  have hmean : ∀ᶠ R in 𝓝[>] (0:ℝ), A 0 ≤ Real.circleAverage A 0 R := by
    filter_upwards [translated_line_support hκ.pos near a b w,self_mem_nhdsWithin] with R hR hr
    rw [show A 0 = H p by simp [A]]
    apply kernel_circle hκ hF p L L.continuous R
    intro y hy
    let f := fun t => F (p + L t - y)
    have hcf : Continuous f := hF.comp ((continuous_const.add L.continuous).sub continuous_const)
    have ht : f 0 ≤ Real.circleAverage f 0 R :=
      circle_of_lower hr hcf.continuousOn (hR y hy)
    rw [show f 0 = F (p - y) by simp [f]] at ht
    exact ht
  rw [mixedValue_leviT p hH.contDiffAt]
  exact mul_nonneg (by norm_num) (levi_of_circle hA hmean)

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
