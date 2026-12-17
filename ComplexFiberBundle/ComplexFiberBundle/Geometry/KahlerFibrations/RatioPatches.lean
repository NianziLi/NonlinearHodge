import ComplexFiberBundle.Geometry.Mabuchi.NormalizedMabuchiPullback
import Mathlib.Geometry.Manifold.Complex

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace Ratio
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    {I : Type*} [Finite I] {V K : I → Set Y}
local notation "J" => 𝓘(ℂ,Coord n)
local notation "C" => 𝓘(ℂ,ℂ)

omit [ChartedSpace (Coord n) Y] in
theorem exists_peak {u : I → Y → ℂ} (hK : ∀ i, IsCompact (K i))
    (h : ∀ i, ContinuousOn (u i) (K i)) {i₀ : I} {y₀ : Y} (hy : y₀ ∈ K i₀) :
    ∃ r : ℝ, (∃ i, ∃ y ∈ K i, ‖u i y‖ = r) ∧ ∀ i, ∀ y ∈ K i, ‖u i y‖ ≤ r := by
  let S := ⋃ i, (fun y => ‖u i y‖) '' K i
  have hc : IsCompact S := isCompact_iUnion (fun i => (hK i).image_of_continuousOn (h i).norm)
  have hn : S.Nonempty := ⟨_,mem_iUnion.mpr ⟨i₀,y₀,hy,rfl⟩⟩
  obtain ⟨r,hr,hm⟩ := hc.exists_isMaxOn hn continuousOn_id
  exact ⟨r,mem_iUnion.mp hr,fun i y hy => hm (mem_iUnion.mpr ⟨i,y,hy,rfl⟩)⟩

def scale (r : ℝ) (u : I → Y → ℂ) (i : I) (y : Y) : ℂ := (r : ℂ)⁻¹ * u i y

omit [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [Finite I] in
theorem scale_norm {r : ℝ} (hr : 0 < r) (u : I → Y → ℂ) (i : I) (y : Y) :
    ‖scale r u i y‖ = ‖u i y‖ / r := by
  rw [scale,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hr.le,div_eq_mul_inv,mul_comm]

omit [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [Finite I] in
theorem change_bound {r t M : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (hM : 0 ≤ M)
    {u : I → Y → ℂ} {i j : I} {y : Y}
    (h : ‖u i y - u j y‖ ≤ M * (1 + t * ‖u j y‖)) (hu : ‖u j y‖ ≤ r) :
    ‖scale r u i y - scale r u j y‖ ≤ M * (r⁻¹ + t) := by
  simp only [scale,←mul_sub,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hr.le]
  calc
    _ ≤ r⁻¹ * (M * (1 + t * r)) := by gcongr; exact h.trans (by gcongr)
    _ = _ := by field_simp

omit [ChartedSpace (Coord n) Y] [Finite I] in
theorem cover_bound {u : I → Y → ℂ} {r t M : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M)
    (sub : ∀ i, K i ⊆ V i) (cov : ∀ y, ∃ i, y ∈ interior (K i))
    (h : ∀ i j, ∀ y ∈ V i ∩ V j, ‖u i y - u j y‖ ≤ M * (1 + t * ‖u j y‖))
    (hu : ∀ i, ∀ y ∈ K i, ‖u i y‖ ≤ r) (i : I) (y : Y) (hy : y ∈ V i) :
    ‖u i y‖ ≤ M * (1 + t * r) + r := by
  obtain ⟨j,hj⟩ := cov y
  have hj' := interior_subset hj
  have h₁ := hu j y hj'
  exact (norm_le_norm_sub_add _ (u j y)).trans (add_le_add
    ((h i j y ⟨hy,sub j hj'⟩).trans (by gcongr)) h₁)

variable [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y]

/-- The normalized local limits agree even at boundary points of the compact
sets. Their common holomorphic function is constant on each component, and the marked values
force it to vanish. -/
theorem vanishing (cov : ∀ y, ∃ i, y ∈ interior (K i))
    {u : ℕ → I → Y → ℂ} {b : I → Y → ℂ} {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ᶠ m in atTop, ∀ i j, ∀ y ∈ K i ∩ K j, ‖u m i y - u m j y‖ ≤ d m)
    (hn : ∀ y, ∃ z ∈ connectedComponent y, ∃ i, z ∈ K i ∧ ∀ᶠ m in atTop, ‖u m i z‖ ≤ d m)
    (hb : ∀ i, TendstoUniformlyOn (fun m => u m i) (b i) atTop (K i) ∧
      ∀ y ∈ interior (K i), MDifferentiableAt J C (b i) y) :
    ∀ᶠ m in atTop, ∀ i, ∀ y ∈ K i, ‖u m i y‖ < 1 := by
  choose j hj using cov
  let f := fun y => b (j y) y
  have eq (i : I) (y : Y) (hi : y ∈ K i) : b i y = f y := by
    have ha := (hb i).1.tendsto_at hi
    have hc := (hb (j y)).1.tendsto_at (interior_subset (hj y))
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    exact le_of_tendsto_of_tendsto (ha.sub hc).norm hd (h.mono fun m hm =>
      hm i (j y) y ⟨hi,interior_subset (hj y)⟩)
  have hf : MDifferentiable J C f := by
    intro y
    apply ((hb (j y)).2 y (hj y)).congr_of_eventuallyEq
    filter_upwards [mem_interior_iff_mem_nhds.mp (hj y)] with z hz
    exact (eq (j y) z hz).symm
  have hz (y : Y) : f y = 0 := by
    obtain ⟨z,hyz,i,hi,he⟩ := hn y
    rw [hf.isLocallyConstant.apply_eq_of_isPreconnected
        isPreconnected_connectedComponent mem_connectedComponent hyz,←eq i z hi]
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto ((hb i).1.tendsto_at hi).norm hd he)
  apply eventually_all.mpr
  intro i
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hb i).1 1 zero_lt_one] with m hm
  intro y hy
  simpa only [eq i y hy,hz,dist_zero_left] using hm y hy

end Ratio
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
